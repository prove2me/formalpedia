-- Prove2me | Theorems.hex_d8.hex_e8.Thm_ScalablePassiveQRAM_Device_thermal_vacuum_block
-- name    : ScalablePassiveQRAM.Device.thermal_vacuum_block
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:39:33.319336+00:00
-- url     : https://prove2.me/theorems/d8e8b7b4-2e50-5010-a976-daf99560463e
-- title:
--   Two-footprint vacuum blocks of the thermal state commute with the outside Hamiltonian
-- statement:
--   Let $n\ge1$, $\Omega>0$, fix addresses $x,y$, and let $\Pi_x,\Pi_y$ be the footprint-vacuum projectors on the auxiliary register. Let $V_{xy}$ be the isometry embedding configurations $o$ of the auxiliary qubits outside $F_x\cup F_y$ into the auxiliary register (empty on $F_x\cup F_y$), and let
--
--   $$K^{xy}_{\mathrm{out},D}=H^{xy}_{\mathrm{out},D}+\sum_{q\in\mathrm{aux}\setminus F_{xy}}\Delta_q n_q$$
--
--   be the outside Hamiltonian of Lemma 7 (Eq. (57)). Then the off-diagonal block of the thermal auxiliary marginal has the form
--
--   $$\Pi_x\,\rho_{\beta,D}\,\Pi_y=V_{xy}\,\omega_{xy}\,V_{xy}^\dagger,\qquad [\omega_{xy},K^{xy}_{\mathrm{out},D}]=0,$$
--
--   for some operator $\omega_{xy}$ on the outside qubits.
--
--   This is Eq. (68) in the proof of Theorem 8: every $\Pi_x$ commutes with $\rho_{\beta,D}$, the vacuum of the union reduces $K_D$ to $P_{AB}\otimes I+I\otimes K^{xy}_{\mathrm{out},D}$, and the outside block is proportional to $e^{-\beta K^{xy}_{\mathrm{out},D}}$.
--
--   **Formalization Note** $V_{xy}$ is the 0/1 matrix `a = outsideConfig n x y o`; $H^{xy}_{\mathrm{out}}$ and the outside pinning are the mission definitions `outsideH` and `outsideP`.
-- source:
--   Siddhartha Jain, Alexander Dalzell, Connor Hann, STOC 2027 submission #129 (October 2026), §4.2, proof of Theorem 8, Eq. (68), p. 29; Lemma 7, Eqs. (54)–(57), p. 27

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance thVacBlockDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance thVacBlockDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem thermal_vacuum_block (n : ℕ) (hn : 1 ≤ n) (Ω Δ β : ℝ) (hΩ : 0 < Ω)
    (D : Database n) (x y : Address n) :
    ∃ ω : Op (OutsideBasis n x y),
      Matrix.diagonal (fun a : AuxBasis n =>
          if ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n x → a q = false
          then (1:ℂ) else 0) * thermalAux n Ω Δ β D *
        Matrix.diagonal (fun a : AuxBasis n =>
          if ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n y → a q = false
          then (1:ℂ) else 0) =
        (Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0) * ω *
          (Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0).conjTranspose ∧
      ω * (outsideH n Ω D x y + outsideP n Δ x y) = (outsideH n Ω D x y + outsideP n Δ x y) * ω := by sorry

end ScalablePassiveQRAM.Device

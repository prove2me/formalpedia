-- Prove2me | Theorems.hex_d5.hex_1b.Thm_ScalablePassiveQRAM_Device_thermal_pair_action
-- name    : ScalablePassiveQRAM.Device.thermal_pair_action
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:39:37.14561+00:00
-- url     : https://prove2.me/theorems/d51b2a49-ddf0-563f-896f-bc4b61e746b1
-- title:
--   Exact thermal query on a two-address vacuum block
-- statement:
--   Let $n\ge1$, $\Omega>0$, fix the database $D$, addresses $x,y$ and bus values $b,b'$. Let $V_{xy}$ embed configurations of the auxiliary qubits outside $F_x\cup F_y$ into the auxiliary register (empty on $F_x\cup F_y$), and let $\omega$ be any operator on the outside qubits commuting with the outside Hamiltonian $K^{xy}_{\mathrm{out},D}=H^{xy}_{\mathrm{out},D}+\sum_{q\notin F_{xy}}\Delta_qn_q$ of Lemma 7. Then one physical query $\mathcal C_D$ (Eq. (62)) acts on the block exactly as the ideal query and leaves the auxiliary block unchanged:
--
--   $$\mathcal C_D\bigl(|x,b\rangle\langle y,b'|\otimes V_{xy}\omega V_{xy}^\dagger\bigr)=|x,b\oplus D_x\rangle\langle y,b'\oplus D_y|\otimes V_{xy}\omega V_{xy}^\dagger .$$
--
--   This is the block form of Eq. (69). By Lemma 7 and Theorem 6, the branch of $x$ (resp. $y$) evolves along its history path and is perfectly transferred to the end of the path, the outside factor evolves by $e^{-iK^{xy}_{\mathrm{out},D}\tau}$, which fixes $\omega$, and the transfer and pinning phases cancel between ket and bra. Decoding then returns $(x,b\oplus D_x)$, and the reset empties the output root carrier.
--
--   **Formalization Note** The block $|x,b\rangle\langle y,b'|\otimes A$ is the matrix with entries $A_{a,a'}$ at rows $((x,b),a)$ and columns $((y,b'),a')$ and zero elsewhere.
-- source:
--   Siddhartha Jain, Alexander Dalzell, Connor Hann, STOC 2027 submission #129 (October 2026), §4.2, proof of Theorem 8, Eq. (69), p. 29; Lemma 7 and Eq. (58), pp. 27–28

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance thPairActDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance thPairActDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem thermal_pair_action (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω)
    (D : Database n) (x y : Address n) (b b' : Bool) (ω : Op (OutsideBasis n x y))
    (hω : ω * (outsideH n Ω D x y + outsideP n Δ x y) = (outsideH n Ω D x y + outsideP n Δ x y) * ω) :
    thermalQuery n Ω Δ D (Matrix.of fun (i j : Logical n × AuxBasis n) =>
        if i.1 = (x, b) ∧ j.1 = (y, b') then
          ((Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0) * ω *
          (Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0).conjTranspose) i.2 j.2 else 0) =
      Matrix.of fun (i j : Logical n × AuxBasis n) =>
        if i.1 = (x, xor b (D x)) ∧ j.1 = (y, xor b' (D y)) then
          ((Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0) * ω *
          (Matrix.of fun (a : AuxBasis n) (o : OutsideBasis n x y) =>
            if a = outsideConfig n x y o then (1:ℂ) else 0).conjTranspose) i.2 j.2 else 0 := by sorry

end ScalablePassiveQRAM.Device

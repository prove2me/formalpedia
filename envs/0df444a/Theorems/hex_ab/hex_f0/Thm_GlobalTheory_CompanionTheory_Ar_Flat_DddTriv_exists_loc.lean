-- Prove2me | Theorems.hex_ab.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_exists_loc
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.exists_loc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:13:29.531542+00:00
-- url     : https://prove2.me/theorems/abf000c7-96d4-49f8-b5cf-6e131bfab54d
-- title:
--   Ddd Triv: exists loc
-- statement:
--   The Ddd Triv construction uses the exists loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLineLatticeTrivialMod.lean#L338-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLineLatticeTrivialMod.lean#L338-L362

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.exists_loc {A B : Lat ξ E} {ϖ : Ω} {N p q : ℕ} {V V' : Submodule Ω E}
    {J J' : Cpt ξ → (E →ₗ[Ω] (Fin N → Ω))} (hA : A.IsVB p V) (hB : B.IsVB q V') {x : Cpt ξ} (hx : ¬ unitAt ξ x ϖ)
    {U₀ : X.Opens} (hU₀ : x.1 ∈ U₀)
    (H : ∀ y : Cpt ξ, y.1 ∈ U₀ → ¬ unitAt ξ y ϖ → SplitModAt A ϖ J x y ∧ SplitModAt B ϖ J' x y ∧
      ∀ w ∈ A y, ∀ w' ∈ B y, dotProduct (J x w) (J' x w') / ϖ ∈ regAt ξ y) :
    ∃ (v : Fin p → E) (w : Fin q → E) (T : Matrix (Fin N) (Fin q) Ω) (U : X.Opens), x.1 ∈ U ∧
      ∀ y : Cpt ξ, y.1 ∈ U → ¬ unitAt ξ y ϖ → Loc A B ϖ J J' x v w T y := by sorry

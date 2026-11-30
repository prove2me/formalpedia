-- Prove2me | Theorems.hex_9d.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_step_bound
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PtInj.step_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:59:48.465354+00:00
-- url     : https://prove2.me/theorems/9d299325-a94e-5029-9501-8b9a2e2a3243
-- title:
--   Pt Inj: step bound
-- statement:
--   The Pt Inj construction uses the step bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValMulLeOfCyclicKer.lean#L225-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValMulLeOfCyclicKer.lean#L225-L316

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_23.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBaseStatement
import Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
import Definitions.hex_44.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtInj
variable {C : Type} [Field C] {v : Valuation C NNReal} {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]

theorem GlobalTheory.CompanionTheory.Ar.Num.PtInj.step_bound (hv : v.Integers R) {M : Submodule R (N → C)} (hF : FStable F M)
    (hmul : ∀ f g, f ∈ M → g ∈ M → f * g ∈ M) (χ : MulChar F R) {u : R}
    (hu : algebraMap R C u = (Fintype.card Fˣ : C)⁻¹) (hc : (Fintype.card Fˣ : C) ≠ 0)
    {K₀ K₁ : Submodule F N} (h01 : K₀ ≤ K₁) (a₁ : K₁ → C)
    (ha₁ : a₁ ∈ eig (M.map (LinearMap.funLeft R C (Subtype.val : K₁ → N))) χ)
    (hker : ∀ g ∈ augIdeal M, (∀ x ∈ K₀, g x = 0) →
      ∃ r : R, ∃ g' ∈ sqIdeal (augIdeal M), ∀ x : K₁,
        proj χ g (x : N) = algebraMap R C r * a₁ x + g' (x : N))
    {x y : NNReal}
    (hB : HasLen v R (OmType (M.map (LinearMap.funLeft R C (Subtype.val : K₁ → N))) χ) x)
    (hD : HasLen v R (OmType (M.map (LinearMap.funLeft R C (Subtype.val : K₀ → N))) χ) y)
    (k : R)
    (hk : k • a₁ ∈ sqIdeal (augIdeal (M.map (LinearMap.funLeft R C (Subtype.val : K₁ → N))))) :
    v (algebraMap R C k) * y ≤ x := by sorry

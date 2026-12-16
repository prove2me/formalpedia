-- Prove2me | Theorems.hex_a8.hex_8c.Thm_GlobalTheory_SmallNorm_exists_small_coprime_norm
-- name    : GlobalTheory.SmallNorm.exists_small_coprime_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:51:00.685265+00:00
-- url     : https://prove2.me/theorems/a88ca3a8-e42d-5425-a2ce-907d79c16673
-- title:
--   Small Norm: exists small coprime norm
-- statement:
--   The Small Norm construction uses the exists small coprime norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallCoprimeNorm.lean#L49-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallCoprimeNorm.lean#L49-L165

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_d0.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExistsSmallMemIdeal
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallCoprimeNorm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SmallNorm
open Module

theorem GlobalTheory.SmallNorm.exists_small_coprime_norm :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (q : ℕ), 1 ≤ q → ∃ C : ℕ,
    ∀ I : Ideal (𝓞 F), I ≠ ⊥ → IsCoprime I (Ideal.span {(q : 𝓞 F)}) →
      ∃ b ∈ I, b ≠ 0 ∧ IsCoprime (Algebra.norm ℤ b) (q : ℤ) ∧
        ∃ k : ℕ, IsTotPos (((k : F)) ^ 2 - (b : F) ^ 2) ∧ k ^ Module.finrank ℚ F ≤ C * Ideal.absNorm I := by sorry

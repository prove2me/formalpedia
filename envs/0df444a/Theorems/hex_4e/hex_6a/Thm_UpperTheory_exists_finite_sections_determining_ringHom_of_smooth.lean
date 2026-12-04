-- Prove2me | Theorems.hex_4e.hex_6a.Thm_UpperTheory_exists_finite_sections_determining_ringHom_of_smooth
-- name    : UpperTheory.exists_finite_sections_determining_ringHom_of_smooth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:32.786268+00:00
-- url     : https://prove2.me/theorems/4e6a1696-6d5c-566f-8a44-c8f63baf992d
-- title:
--   Upper Theory: exists finite sections determining ring Hom of smooth
-- statement:
--   The Upper Theory construction uses the exists finite sections determining ring Hom of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/ExistsFiniteSectionsDeterminingRingHomOfSmooth.lean#L11-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/ExistsFiniteSectionsDeterminingRingHomOfSmooth.lean#L11-L54

import Definitions.hex_19.hex_4b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrystallineComparison
import Definitions.hex_b1.hex_d3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TestFactsAlt
import Definitions.hex_bb.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitsOfSplitOn
import Definitions.hex_06.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PSecChart
import Definitions.hex_c8.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PPtChart
import Definitions.hex_cc.hex_61.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PMatchVal
import Definitions.hex_ed.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PSnBasic
import Definitions.hex_57.hex_97.Def_Development_AutomorphicArithmetic_EtaleIdempotents_ExistsFiniteSectionsDeterminingRingHomOfSmooth
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison UpperTheory.Ru.crystallineComparison UpperTheory.Gal.crystallineComparison

theorem UpperTheory.exists_finite_sections_determining_ringHom_of_smooth :
    ∀ {O : Type} [CommRing O] {Y : Scheme.{0}} (q : Y ⟶ Spec (CommRingCat.of O)), Smooth q →
        ∀ {V : Y.Opens} (hV : IsAffineOpen V),
        ∃ (k : ℕ) (x : Fin k → Γ(Y, V)), ∀ (R : Type) [CommRing R] (f₁ f₂ : Γ(Y, V) →+* R),
          ptOf hV R f₁ ≫ q = ptOf hV R f₂ ≫ q → (∀ i, f₁ (x i) = f₂ (x i)) → f₁ = f₂ := by sorry

-- Prove2me | Theorems.hex_6c.hex_c0.Thm_GlobalTheory_FinExt_exists_preservesFilteredColimits_isIso
-- name    : GlobalTheory.FinExt.exists_preservesFilteredColimits_isIso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:26:10.079554+00:00
-- url     : https://prove2.me/theorems/6cc0711c-d419-57d4-8248-06873ec7d4cb
-- title:
--   Fin Ext: exists preserves Filtered Colimits is Iso
-- statement:
--   The Fin Ext construction uses the exists preserves Filtered Colimits is Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPreservesFilteredColimitsIsoOnFiniteType.lean#L82-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPreservesFilteredColimitsIsoOnFiniteType.lean#L82-L102

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_48.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeIntHomFilteredColimit
import Definitions.hex_60.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreservesFilteredColimitsIsoOnFiniteType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.FinExt

theorem GlobalTheory.FinExt.exists_preservesFilteredColimits_isIso :
    ∀ (𝒜 : Type 2) [Category.{1} 𝒜] [HasColimitsOfSize.{1, 1} 𝒜] (M : CommRingCat.{0} ⥤ 𝒜),
      ∃ (N : CommRingCat.{0} ⥤ 𝒜) (ε : N ⟶ M), PreservesFilteredColimitsOfSize.{0, 0} N ∧
        (∀ A : CommRingCat.{0}, Algebra.FiniteType ℤ A → IsIso (ε.app A)) := by sorry

-- Prove2me | Theorems.hex_70.hex_02.Thm_GlobalTheory_FinExt_preservesFilteredColimits_of_isPointwiseLeftKanExtension
-- name    : GlobalTheory.FinExt.preservesFilteredColimits_of_isPointwiseLeftKanExtension
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:26:10.890018+00:00
-- url     : https://prove2.me/theorems/700208ad-c007-5593-a719-f619adae48f7
-- title:
--   Fin Ext: preserves Filtered Colimits of is Pointwise Left Kan Extension
-- statement:
--   The Fin Ext construction uses the preserves Filtered Colimits of is Pointwise Left Kan Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPreservesFilteredColimitsIsoOnFiniteType.lean#L35-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPreservesFilteredColimitsIsoOnFiniteType.lean#L35-L78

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
variable {H : Type*} [Category H] {G : finTypeZ.FullSubcategory ⥤ H}
  {E : finTypeZ.ι.LeftExtension G}

theorem GlobalTheory.FinExt.preservesFilteredColimits_of_isPointwiseLeftKanExtension
    (hE : E.IsPointwiseLeftKanExtension) : PreservesFilteredColimitsOfSize.{0, 0} E.right := by sorry

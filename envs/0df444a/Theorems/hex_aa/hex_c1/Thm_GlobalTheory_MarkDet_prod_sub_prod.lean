-- Prove2me | Theorems.hex_aa.hex_c1.Thm_GlobalTheory_MarkDet_prod_sub_prod
-- name    : GlobalTheory.MarkDet.prod_sub_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:03:08.269461+00:00
-- url     : https://prove2.me/theorems/aac13dd4-7af5-50ef-bcce-19ee6413cc1f
-- title:
--   Mark Det: prod sub prod
-- statement:
--   The Mark Det construction uses the prod sub prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/DetOneAddSubOne.lean#L21-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/DetOneAddSubOne.lean#L21-L37

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_4b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOneAddSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MarkDet
open NumberField IsDedekindDomain GlobalTheory.AdLat
open scoped TensorProduct Matrix nonZeroDivisors
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.MarkDet.prod_sub_prod {ι : Type} (M : ℕ) (s : Finset ι) (I : ι → FractionalIdeal (𝓞 E)⁰ E)
    (y z : ι → RA F E) (hy : ∀ i, y i ∈ hat1 F (I i : Set E)) (hz : ∀ i, z i ∈ hat1 F (I i : Set E)) :
    ∃ w ∈ hat1 F ((∏ i ∈ s, I i : FractionalIdeal (𝓞 E)⁰ E) : Set E),
      ∏ i ∈ s, (y i + M • z i) - ∏ i ∈ s, y i = M • w := by sorry

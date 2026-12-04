-- Prove2me | Theorems.hex_87.hex_b6.Thm_GlobalTheory_SemistableModel_evalQ_algebraMap
-- name    : GlobalTheory.SemistableModel.evalQ_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:26:13.370581+00:00
-- url     : https://prove2.me/theorems/87b6e647-80b9-5d58-a349-617a32bf09e9
-- title:
--   Semistable Model: eval Q algebra Map
-- statement:
--   The Semistable Model construction uses the eval Q algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsStrictlySemistableBase.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsStrictlySemistableBase.lean#L20-L23

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f7.hex_0b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsStrictlySemistableBase_32f3e6770f7c7d97
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.SemistableModel

theorem GlobalTheory.SemistableModel.evalQ_algebraMap (O : Type) [CommRing O] (ϖ : O) (o : O) :
    evalQ O ϖ (algebraMap O _ o) = o := by sorry

-- Prove2me | Theorems.hex_a3.hex_70.Thm_GlobalTheory_ofRings_finitary
-- name    : GlobalTheory.ofRings_finitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:42:18.311837+00:00
-- url     : https://prove2.me/theorems/a3701bf3-a031-53e1-84bd-b44a9cc034be
-- title:
--   Global Theory: of Rings finitary
-- statement:
--   The Global Theory construction uses the of Rings finitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafOfRingFunctorIsFinitary.lean#L48-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafOfRingFunctorIsFinitary.lean#L48-L71

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_8e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafOfRingFunctorSectionsLocallyBijective
import Definitions.hex_a5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitaryOfLocallyBijectiveFromFilteredFunctorStatement
import Definitions.hex_5d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafOfRingFunctorIsFinitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.ofRings_finitary : ∀ (R : Type) [CommRing R] (M : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} R)), PreservesFilteredColimitsOfSize.{0, 0} M → Finitary (ofRings R M) := by sorry

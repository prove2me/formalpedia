-- Prove2me | Theorems.hex_6e.hex_e3.Thm_GlobalTheory_adelicUnitaryHaar_holds
-- name    : GlobalTheory.adelicUnitaryHaar_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:32:07.477369+00:00
-- url     : https://prove2.me/theorems/6ee38910-1b05-58e6-865f-5f96d84369dd
-- title:
--   Global Theory: adelic Unitary Haar holds
-- statement:
--   The Global Theory construction uses the adelic Unitary Haar holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicUnitaryGroupHaarPropertiesProof.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicUnitaryGroupHaarPropertiesProof.lean#L12-L16

import Mathlib
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_7a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicUnitaryGroupStabilisersUnimodularStatement
import Definitions.hex_49.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ArchimedeanUnitaryGroupStabilisersUnimodularStatement
import Definitions.hex_5a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdelicUnitaryGroupStabilizersUnimodularStatement
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnitaryGroupStabilizersUnimodularFinitePlacStatement
import Definitions.hex_8c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomainStatement
import Definitions.hex_b0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsCountableDiscreteWithFundDomainsRationalVectorStatement
import Definitions.hex_7a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicUnitaryGroupHaarPropertiesProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.adelicUnitaryHaar_holds : GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure.AdelicUnitaryHaar := by sorry

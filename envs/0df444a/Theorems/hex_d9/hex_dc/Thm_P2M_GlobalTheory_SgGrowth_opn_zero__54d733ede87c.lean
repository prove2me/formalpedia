-- Prove2me | Theorems.hex_d9.hex_dc.Thm_P2M_GlobalTheory_SgGrowth_opn_zero__54d733ede87c
-- name    : P2M_GlobalTheory_SgGrowth_opn_zero__54d733ede87c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:14:27.846307+00:00
-- url     : https://prove2.me/theorems/d9dc858e-9806-5588-85ad-293faad05c2f
-- title:
--   P2 M Global Theory Sg Growth opn zero  54d733ede87c: P2 M Global Theory Sg Growth opn zero  54d733ede87c
-- statement:
--   The P2 M Global Theory Sg Growth opn zero  54d733ede87c construction uses the P2 M Global Theory Sg Growth opn zero  54d733ede87c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselOpNormPowerIntegralLtTopClosedSubgroup.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselOpNormPowerIntegralLtTopClosedSubgroup.lean#L46-L47

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactNormBoundedBesselClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SgGrowth
variable {k r : ℕ}

theorem P2M_GlobalTheory_SgGrowth_opn_zero__54d733ede87c : opn (0 : Mat k r) = 0 := by sorry

alias «GlobalTheory».«SgGrowth».«opn_zero'» := P2M_GlobalTheory_SgGrowth_opn_zero__54d733ede87c

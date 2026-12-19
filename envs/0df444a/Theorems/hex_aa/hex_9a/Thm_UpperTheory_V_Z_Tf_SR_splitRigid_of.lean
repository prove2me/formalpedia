-- Prove2me | Theorems.hex_aa.hex_9a.Thm_UpperTheory_V_Z_Tf_SR_splitRigid_of
-- name    : UpperTheory.V.Z.Tf.SR.splitRigid_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T01:36:49.683255+00:00
-- url     : https://prove2.me/theorems/aa9ab829-6c0a-5816-a4f7-58a68c6cdaa7
-- title:
--   SR: split Rigid of
-- statement:
--   The SR construction uses the split Rigid of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/SplitRigidity/ListOfMultiset.lean#L43-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/SplitRigidity/ListOfMultiset.lean#L43-L156

import Definitions.hex_24.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_SplitRigidity_SplitRigidAlt
import Definitions.hex_45.hex_69.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_JacquetShalikaRigidity
import Definitions.hex_6b.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_AbsRigClosed
import Definitions.hex_82.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_FormsFiniteGL
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalGLLocalComponentsEventuallySatake
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_SplitRigidity_ListOfMultiset
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_57.hex_3d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SR
import Theorems.hex_fb.hex_05.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_SR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F UpperTheory.V.Z.Tf.GOne UpperTheory.V.Z.Tf.SR Formalism.L2.Host
open PositivityTheory.RgJS

theorem UpperTheory.V.Z.Tf.SR.splitRigid_of (hSh : ShareBd) (hAS : AbsShare) (hTw : AntiTw) : SplitRigid := by sorry

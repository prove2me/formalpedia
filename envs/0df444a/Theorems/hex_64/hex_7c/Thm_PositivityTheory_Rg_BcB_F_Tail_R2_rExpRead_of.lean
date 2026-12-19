-- Prove2me | Theorems.hex_64.hex_7c.Thm_PositivityTheory_Rg_BcB_F_Tail_R2_rExpRead_of
-- name    : PositivityTheory.Rg.BcB.F.Tail.R2.rExpRead_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T01:19:28.66391+00:00
-- url     : https://prove2.me/theorems/647ce97e-461e-5af8-948f-247635138e84
-- title:
--   R2: r Exp Read of
-- statement:
--   The R2 construction uses the r Exp Read of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/RExpRead.lean#L114-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/RExpRead.lean#L114-L155

import Definitions.hex_0d.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_JoinType
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_63.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ExpToSat
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_99.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeEigenFiniteStatement
import Definitions.hex_94.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorHeckeStatement
import Definitions.hex_2a.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEigenStatement
import Definitions.hex_f9.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEigenRealStatement
import Definitions.hex_04.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionFixedStatement
import Definitions.hex_2e.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubEigenTailHeckeStatement
import Definitions.hex_e8.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCountTailStatement
import Definitions.hex_46.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusExponentTailStatement
import Definitions.hex_fb.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardBlocksExponentStatement
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LeOfAddNegOne
import Definitions.hex_ac.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentToSaturationStatement
import Definitions.hex_ad.hex_48.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_RExpRead
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail
open PositivityTheory.Rg.BcB.F.Tail.R2
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
set_option maxHeartbeats 1000000

theorem PositivityTheory.Rg.BcB.F.Tail.R2.rExpRead_of (h0 : PExp.HkEFin) (h1 : PExp.TensHk) (h2 : PExp.TensEig) (h3 : PExp.TensEigR)
    (h4 : PExp.ContrFix) (hSub : PExp.SubEig) (hCC0 : PExp.CosetCount) (hTE : PExp.TorusExp) (hDl : PExp.DlBridge)
    (hES : PExp.ExpToSat) : RExpRead := by sorry

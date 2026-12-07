-- Prove2me | Theorems.hex_d3.hex_52.Thm_GlobalTheory_RealMove_frMove_mul
-- name    : GlobalTheory.RealMove.frMove_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:11:48.245878+00:00
-- url     : https://prove2.me/theorems/d352c76f-f7ee-56c4-ac36-345c54466bc5
-- title:
--   Real Move: fr Move mul
-- statement:
--   The Real Move construction uses the fr Move mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationRealMovesFrameDetChar.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationRealMovesFrameDetChar.lean#L33-L47

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_d5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CplxOfFrame
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulConjSelf
import Definitions.hex_b3.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompAtMtMul
import Definitions.hex_1e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaReadingLinearInjectiveAtOrthonormalFrameStatement
import Definitions.hex_8a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerThetaFunctionsReadingTestFunctionFramesStatement
import Definitions.hex_02.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumCompactVacuumReadsDetCharacterStatement
import Definitions.hex_52.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthonormalFrameReadingEqConjugateDatumThetaStatement
import Definitions.hex_96.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionTranslatesThetaByUnitScalar
import Definitions.hex_94.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionFundamentalDomainInnerProductBasic
import Definitions.hex_ca.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationRealMovesFrameDetChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RealMove

theorem GlobalTheory.RealMove.frMove_mul {D : D7} (θ : InfFam D) (W : HSp D) (X : Data D.host.E W.rank) (hX : IsMod W rfl X)
    (u v : GA D W) (x : Frame X.Ψ W.rank) :
    frMove θ W rfl X (u * v) x = frMove θ W rfl X u (frMove θ W rfl X v x) := by sorry

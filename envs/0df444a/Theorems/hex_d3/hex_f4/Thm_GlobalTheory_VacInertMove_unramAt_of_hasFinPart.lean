-- Prove2me | Theorems.hex_d3.hex_f4.Thm_GlobalTheory_VacInertMove_unramAt_of_hasFinPart
-- name    : GlobalTheory.VacInertMove.unramAt_of_hasFinPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:35:41.897512+00:00
-- url     : https://prove2.me/theorems/d3f45ffa-f7cf-5fec-aa46-25d034217789
-- title:
--   Vac Inert Move: unram At of has Fin Part
-- statement:
--   The Vac Inert Move construction uses the unram At of has Fin Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertIntegralPointsFixAdelicClassicalVacuum.lean#L181-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertIntegralPointsFixAdelicClassicalVacuum.lean#L181-L202

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroStandardThetaLineReadAdelic
import Definitions.hex_09.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergTranslateFixesThetaDeepLevel
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsEtaTildeUnramified
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorLatticeStabiliserFixesVacuumNonsplit
import Definitions.hex_84.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairUnitModulusFactor
import Definitions.hex_a4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeOIffScaleMulFinitePartMemIdealLatticeStatement
import Definitions.hex_1e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePartRationalTensorZeroAtPrimeIffPlaceIdemStatement
import Definitions.hex_28.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimeIffNonSplitPlaceIdempotentStatement
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertIntegralPointsFixAdelicClassicalVacuum
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacInertMove
open GlobalTheory.WeilParts GlobalTheory.IdemSupport GlobalTheory.LocalGlobalChar Filter Topology
open GlobalTheory.BotClassDict (finQ)
open GlobalTheory.VacRead (lsB)
variable {D : D7}

theorem GlobalTheory.VacInertMove.unramAt_of_hasFinPart {χ : (AE D)ˣ →* Circle} {N : ℕ} {c : HeckeU D N} {e : ℤ} (h : HasFinPart χ c e)
    {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F} (hv : NonSplitAt D v ε) : UnramAt ε χ := by sorry

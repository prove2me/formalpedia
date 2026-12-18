-- Prove2me | Theorems.hex_93.hex_a4.Thm_GlobalTheory_BotDict_gBig_three
-- name    : GlobalTheory.BotDict.gBig_three
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:20:33.333697+00:00
-- url     : https://prove2.me/theorems/93a4a872-3c75-5d5c-8222-5379cf18d0c4
-- title:
--   Bot Dict: g Big three
-- statement:
--   The Bot Dict construction uses the g Big three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteBottomDictionaryFramesExponentsKernel.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteBottomDictionaryFramesExponentsKernel.lean#L27-L42

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_4f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BottomExistsIntegrable
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_71.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSignatureOfGramEqOne
import Definitions.hex_d0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleFirstFiniteDatumStandardIsVacuumDatuStatement
import Definitions.hex_9f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleSecondFiniteDatumStandardIsVacuumDatStatement
import Definitions.hex_91.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomRanksArithmeticLargeGridsStatement
import Definitions.hex_49.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomInfinityExponentsGapLargeGridsStatement
import Definitions.hex_92.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleFinitePlacesUnramOrSplitStatement
import Definitions.hex_aa.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomDictionaryFramesExponentsKernel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SquareComm
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.BotDict
open GlobalTheory.ChainFr

theorem GlobalTheory.BotDict.gBig_three {P Q R S : GP} (hP : GBig P) (hQ : GBig Q) (hR : GBig R)
    (h : ∀ {D : D7} {T : Type} {Lc : LevCh D T} {sc : Consts} (G : GridData Lc sc) (μ₀ : T) (C x b : ℝ),
      Lc.Is μ₀ → P G μ₀ C x b → Q G μ₀ C x b → R G μ₀ C x b → S G μ₀ C x b) : GBig S := by sorry

-- Prove2me | Theorems.hex_ca.hex_5c.Thm_GlobalTheory_HolDict_BaseFrame_archM_det
-- name    : GlobalTheory.HolDict.BaseFrame.archM_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:35:35.823552+00:00
-- url     : https://prove2.me/theorems/ca5cae9a-c44e-542f-aadc-d7139316e2fe
-- title:
--   Base Frame: arch M det
-- statement:
--   The Base Frame construction uses the arch M det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseFrameOfRealizationModels.lean#L164-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseFrameOfRealizationModels.lean#L164-L170

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_6e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitary
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_53.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddSmulMemUnitary
import Definitions.hex_43.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameOfRealizationModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BaseFrame
open ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7}

theorem GlobalTheory.HolDict.BaseFrame.archM_det (V : HSp D) (θ : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) (g : GA D V) :
    (archM V θ g).det ≠ 0 := by sorry

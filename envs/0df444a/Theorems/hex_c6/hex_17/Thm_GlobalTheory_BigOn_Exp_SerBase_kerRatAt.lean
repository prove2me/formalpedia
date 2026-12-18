-- Prove2me | Theorems.hex_c6.hex_17.Thm_GlobalTheory_BigOn_Exp_SerBase_kerRatAt
-- name    : GlobalTheory.BigOn.Exp.SerBase.kerRatAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:29:58.106918+00:00
-- url     : https://prove2.me/theorems/c617088c-43e2-50f1-80da-01aa8cc45e81
-- title:
--   Ser Base: ker Rat At
-- statement:
--   The Ser Base construction uses the ker Rat At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivativeSubmoduleStable.lean#L97-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivativeSubmoduleStable.lean#L97-L135

import Mathlib
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullHeckeRealDatMovedReadings
import Definitions.hex_03.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHypothesisInHalfGeometryStatement
import Definitions.hex_42.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationLawsCentralMovedReadingsStatement
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeriesRationalityBackFromMovedReadingsStatement
import Definitions.hex_34.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadPrimeMemExceptionalSetStatement
import Definitions.hex_38.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiAtComp
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowWeightStatement
import Definitions.hex_53.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicFormEqRationalPhaseKernelSeriesStatement
import Definitions.hex_00.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitModulusRationalPhaseMemCoefficientFieldStatement
import Definitions.hex_bf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeSubmoduleStable
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT Formalism.IndefR.Datum GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.OnCmp
open GlobalTheory.BigOn GlobalTheory.BigOn.Exp Formalism.L2.Theta GlobalTheory.ExportSeries GlobalTheory.ConjTwist GlobalTheory.FlatVecSum GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels
open GlobalTheory.BigOn.Exp.SerBase
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase
open GlobalTheory.RealGeo GlobalTheory.Unframe GlobalTheory.UnframePt

theorem GlobalTheory.BigOn.Exp.SerBase.kerRatAt : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.RayClassFieldSt →
    GlobalTheory.SerStd.SeriesRatS → KerRatAt := by sorry

-- Prove2me | Theorems.hex_6e.hex_5c.Thm_GlobalTheory_TraceRatPf_traceRat
-- name    : GlobalTheory.TraceRatPf.traceRat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:03:30.53078+00:00
-- url     : https://prove2.me/theorems/6e5c7fae-54fd-58f8-a438-a54089b62ff4
-- title:
--   Trace Rat Pf: trace Rat
-- statement:
--   The Trace Rat Pf construction uses the trace Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelTraceAlgebraicAtLowestTypes.lean#L177-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelTraceAlgebraicAtLowestTypes.lean#L177-L192

import Mathlib
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_61.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanTranslatesEqTop
import Definitions.hex_8b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SingleThetaSeriesKEquivariantLowestType
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDiscreteSeriesLowestKTypeSmoothIrredu
import Definitions.hex_75.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolShapeOfOverK
import Definitions.hex_98.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelSpanOverClasses
import Definitions.hex_58.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelTraceAlgebraicAtLowestTypes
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open GlobalTheory.BigTop GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Classical
open GlobalTheory GlobalTheory.TraceRatPf

theorem GlobalTheory.TraceRatPf.traceRat : TraceRat := by sorry

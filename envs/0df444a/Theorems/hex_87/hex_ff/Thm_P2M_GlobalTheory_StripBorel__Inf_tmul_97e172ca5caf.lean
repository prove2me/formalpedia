-- Prove2me | Theorems.hex_87.hex_ff.Thm_P2M_GlobalTheory_StripBorel__Inf_tmul_97e172ca5caf
-- name    : P2M_GlobalTheory_StripBorel__Inf_tmul_97e172ca5caf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T18:01:36.671568+00:00
-- url     : https://prove2.me/theorems/87ffec6d-bd66-5b6c-b364-f95c6a23be78
-- title:
--   P2 M Global Theory Strip Borel  Inf tmul 97e172ca5caf: P2 M Global Theory Strip Borel  Inf tmul 97e172ca5caf
-- statement:
--   The P2 M Global Theory Strip Borel  Inf tmul 97e172ca5caf construction uses the P2 M Global Theory Strip Borel  Inf tmul 97e172ca5caf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicStripSetMeasurableReadOnRealPart.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicStripSetMeasurableReadOnRealPart.lean#L37-L38

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_14.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicStripSetMeasurableReadOnRealPart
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
open GlobalTheory GlobalTheory.StripBorel
variable {D : D7}

theorem P2M_GlobalTheory_StripBorel__Inf_tmul_97e172ca5caf (b : Ainf D.host.F) (x : D.host.E) : ιInf D (b ⊗ₜ[D.host.F] x) = inlA D b ⊗ₜ[D.host.F] x := by sorry

alias «GlobalTheory».«StripBorel».«ιInf_tmul» := P2M_GlobalTheory_StripBorel__Inf_tmul_97e172ca5caf

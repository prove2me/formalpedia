-- Prove2me | Theorems.hex_6a.hex_7a.Thm_P2M_GlobalTheory_AscFin_SplitVac_isHalf_mul_right__b20b17915992
-- name    : P2M_GlobalTheory_AscFin_SplitVac_isHalf_mul_right__b20b17915992
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:55:48.029914+00:00
-- url     : https://prove2.me/theorems/6a7a3b5e-69e6-5226-8c76-3e5012cf7f36
-- title:
--   P2 M Global Theory Asc Fin Split Vac is Half mul right  b20b17915992: P2 M Global Theory Asc Fin Split Vac is Half mul right  b20b17915992
-- statement:
--   The P2 M Global Theory Asc Fin Split Vac is Half mul right  b20b17915992 construction uses the P2 M Global Theory Asc Fin Split Vac is Half mul right  b20b17915992 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubleMixedModelSupportedClassSubsetSplitLattice.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubleMixedModelSupportedClassSubsetSplitLattice.lean#L47-L48

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_41.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleMixedModelSupportedClassSubsetSplitLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.SplitVac
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {m n k : ℕ} {e : AE D}

theorem P2M_GlobalTheory_AscFin_SplitVac_isHalf_mul_right__b20b17915992 {x : Mx D m n} (hx : IsHalf e x) (M : Mx D n k) : IsHalf e (x * M) := by sorry

alias «GlobalTheory».«AscFin».«SplitVac».«isHalf_mul_right'» := P2M_GlobalTheory_AscFin_SplitVac_isHalf_mul_right__b20b17915992

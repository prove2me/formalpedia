-- Prove2me | Theorems.hex_d3.hex_58.Thm_P2M_GlobalTheory_XCharBF_HatCoord_e__scaled_f7ff4d006153
-- name    : P2M_GlobalTheory_XCharBF_HatCoord_e__scaled_f7ff4d006153
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:57:28.580523+00:00
-- url     : https://prove2.me/theorems/d358eb80-d0e0-5bcf-9842-ad0dc8b5abf0
-- title:
--   P2 M Global Theory XChar BF Hat Coord e  scaled f7ff4d006153: P2 M Global Theory XChar BF Hat Coord e  scaled f7ff4d006153
-- statement:
--   The P2 M Global Theory XChar BF Hat Coord e  scaled f7ff4d006153 construction uses the P2 M Global Theory XChar BF Hat Coord e  scaled f7ff4d006153 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompletedDiagonalCoordinateMemCompletionConjAA.lean#L44-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompletedDiagonalCoordinateMemCompletionConjAA.lean#L44-L66

import Mathlib
import Definitions.hex_d5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulMemComplId
import Definitions.hex_38.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselVertexLatticeSplitsAlongWitt
import Definitions.hex_54.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletedDiagonalCoordinateMemCompletionConjAA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.XCharBF
noncomputable section
open GlobalTheory GlobalTheory.XCharBF GlobalTheory.XCharBF.HatCoord
open GlobalTheory.MonoBes
open scoped Pointwise
variable {D : D7}
variable {A B B₀ : HSp D} {c ρ : ℕ}

theorem P2M_GlobalTheory_XCharBF_HatCoord_e__scaled_f7ff4d006153 (a : HermitianOrthogonalExtensionData A B c (-1)) (d : HypDec B B₀ ρ) (hd : IsAuxiliaryVectorWittDec a d) (hc : 2 * ρ ≤ c) (i : Fin ρ)
    (k : Fin B.rank) :
    star ((-D.host.xi0) ^ (i.1 + 1)) * d.e' k i = a.a k (Fin.castLE (by omega) i : Fin c).rev := by sorry

alias «GlobalTheory».«XCharBF».«HatCoord».«e'_scaled» := P2M_GlobalTheory_XCharBF_HatCoord_e__scaled_f7ff4d006153

-- Prove2me | Theorems.hex_8b.hex_5a.Thm_P2M_GlobalTheory_XCharBF_HatCoord_modulBar_ne_bot__4234303de501
-- name    : P2M_GlobalTheory_XCharBF_HatCoord_modulBar_ne_bot__4234303de501
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:58:08.227304+00:00
-- url     : https://prove2.me/theorems/8b5a473c-5f6a-555c-9a56-11cb6a5a89b2
-- title:
--   P2 M Global Theory XChar BF Hat Coord modul Bar ne bot  4234303de501: P2 M Global Theory XChar BF Hat Coord modul Bar ne bot  4234303de501
-- statement:
--   The P2 M Global Theory XChar BF Hat Coord modul Bar ne bot  4234303de501 construction uses the P2 M Global Theory XChar BF Hat Coord modul Bar ne bot  4234303de501 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompletedDiagonalCoordinateMemCompletionConjAA.lean#L147-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompletedDiagonalCoordinateMemCompletionConjAA.lean#L147-L154

import Mathlib
import Definitions.hex_d5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulMemComplId
import Definitions.hex_38.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselVertexLatticeSplitsAlongWitt
import Definitions.hex_54.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletedDiagonalCoordinateMemCompletionConjAA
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
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {F : Frames G}

theorem P2M_GlobalTheory_XCharBF_HatCoord_modulBar_ne_bot__4234303de501 (P : Places L) (sc : Consts) : P.modulBar sc ≠ ⊥ := by sorry

alias «GlobalTheory».«XCharBF».«HatCoord».«modulBar_ne_bot'» := P2M_GlobalTheory_XCharBF_HatCoord_modulBar_ne_bot__4234303de501

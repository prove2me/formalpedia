-- Prove2me | Theorems.hex_9d.hex_6f.Thm_GlobalTheory_T_orthogonal_projection_preserves_depth_lattice
-- name    : GlobalTheory.T.orthogonal_projection_preserves_depth_lattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T07:12:59.495644+00:00
-- url     : https://prove2.me/theorems/9d6f2d0f-5bba-5432-bf99-9b2579ccc78a
-- title:
--   T: orthogonal projection preserves depth lattice
-- statement:
--   The T construction uses the orthogonal projection preserves depth lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OrthogonalProjectionPreservesDepthLatticeStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OrthogonalProjectionPreservesDepthLatticeStatement.lean#L12-L13

import Mathlib
import Definitions.hex_06.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrthogonalProjectionPreservesDepthLattice
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_c4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrthogonalProjectionPreservesDepthLatticeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.orthogonal_projection_preserves_depth_lattice : OnStd fun {D} _ _ _ {G} _ F => ∀ u ∈ latCore G 0, F.oz.jA ⬝ (F.oz.pA ⬝ u) ∈ latCore G 0 := by sorry

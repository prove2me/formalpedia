-- Prove2me | Theorems.hex_d6.hex_a7.Thm_GlobalTheory_T_exists_ne_zero_vacuum_besselLineLattice_rankZero
-- name    : GlobalTheory.T.exists_ne_zero_vacuum_besselLineLattice_rankZero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:40:16.476465+00:00
-- url     : https://prove2.me/theorems/d6a77ed6-f21b-525a-ad66-f7ab4e11653d
-- title:
--   T: exists ne zero vacuum bessel Line Lattice rank Zero
-- statement:
--   The T construction uses the exists ne zero vacuum bessel Line Lattice rank Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsNeZeroVacuumBesselLineLatticeRankZeroStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsNeZeroVacuumBesselLineLatticeRankZeroStatement.lean#L12-L13

import Mathlib
import Definitions.hex_fe.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroVacuumBesselLineLatticeRankZero
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroVacuumBesselLineLatticeRankZeroStatement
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

theorem GlobalTheory.T.exists_ne_zero_vacuum_besselLineLattice_rankZero : OnStd fun {D} _ _ _ {G} W F => ∃ Φ₀, VacG W.ψ _ _ (lineLat F 0) Φ₀ ∧ Φ₀ ≠ 0 := by sorry

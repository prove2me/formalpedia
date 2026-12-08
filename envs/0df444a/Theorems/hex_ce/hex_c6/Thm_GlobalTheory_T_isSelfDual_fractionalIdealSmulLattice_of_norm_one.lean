-- Prove2me | Theorems.hex_ce.hex_c6.Thm_GlobalTheory_T_isSelfDual_fractionalIdealSmulLattice_of_norm_one
-- name    : GlobalTheory.T.isSelfDual_fractionalIdealSmulLattice_of_norm_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:09:58.387405+00:00
-- url     : https://prove2.me/theorems/cec68e9a-344b-5522-9def-200e38d6783f
-- title:
--   T: is Self Dual fractional Ideal Smul Lattice of norm one
-- statement:
--   The T construction uses the is Self Dual fractional Ideal Smul Lattice of norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualFractionalIdealSmulLatticeOfNormOneStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualFractionalIdealSmulLatticeOfNormOneStatement.lean#L12-L13

import Mathlib
import Definitions.hex_32.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualFractionalIdealSmulLatticeOfNormOne
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_32.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualFractionalIdealSmulLatticeOfNormOneStatement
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

theorem GlobalTheory.T.isSelfDual_fractionalIdealSmulLattice_of_norm_one : ∀ {D : D7} (S : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (I I' : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E), IsSelfDualC S Λ → I * I' = 1 → (∀ x : D.host.E, x ∈ I' ↔ star x ∈ I) → IsSelfDualC S (idLat I Λ) := by sorry

-- Prove2me | Theorems.hex_a3.hex_0c.Thm_P2M_GlobalTheory_intAf_div_prime_to_place__f1dce844e5f9
-- name    : P2M_GlobalTheory_intAf_div_prime_to_place__f1dce844e5f9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:58:22.592638+00:00
-- url     : https://prove2.me/theorems/a30c35bc-0e04-50f7-a0e7-0bb6fc9209a6
-- title:
--   P2 M Global Theory int Af div prime to place  f1dce844e5f9: P2 M Global Theory int Af div prime to place  f1dce844e5f9
-- statement:
--   The P2 M Global Theory int Af div prime to place  f1dce844e5f9 construction uses the P2 M Global Theory int Af div prime to place  f1dce844e5f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralFiniteAdeleSupportedDivPrimeToPlace.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralFiniteAdeleSupportedDivPrimeToPlace.lean#L41-L42

import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_cb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFiniteAdeleSupportedDivPrimeToPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem P2M_GlobalTheory_intAf_div_prime_to_place__f1dce844e5f9 : ∀ (D : D7) (v : GlobalTheory.FinPl.Pl D) (d : 𝓞 D.host.F), d ∉ v.asIdeal → ∀ α ∈ intAf D.host.F, (∀ w, ¬ w = v → evalV D.host.F w α = 0) → ∃ α' ∈ intAf D.host.F, (∀ w, ¬ w = v → evalV D.host.F w α' = 0) ∧ α = α' * algebraMap D.host.F (Af D.host.F) (d : D.host.F) := by sorry

alias «GlobalTheory».«intAf_div_prime_to_place'» := P2M_GlobalTheory_intAf_div_prime_to_place__f1dce844e5f9

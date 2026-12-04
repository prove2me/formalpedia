-- Prove2me | Theorems.hex_4e.hex_a7.Thm_GlobalTheory_FrobCoef_coeff_frob_single
-- name    : GlobalTheory.FrobCoef.coeff_frob_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:55:26.107347+00:00
-- url     : https://prove2.me/theorems/4ea74082-65d5-5d0e-ab86-a1a33c8bc337
-- title:
--   Frob Coef: coeff frob single
-- statement:
--   The Frob Coef construction uses the coeff frob single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffPLogarithmsEqInvFrobeniusMatrix.lean#L12-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffPLogarithmsEqInvFrobeniusMatrix.lean#L12-L42

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_42.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPLogarithmsEqInvFrobeniusMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrobCoef

theorem GlobalTheory.FrobCoef.coeff_frob_single (p : ℕ) [hp : Fact p.Prime] {Q : Type} [CommRing Q] {d : ℕ}
    (s : Q →+* Q) (f : MvPowerSeries (Fin d) Q) (j : Fin d) :
    coeff (Finsupp.single j p) (frob p s f) = s (lin f j) := by sorry

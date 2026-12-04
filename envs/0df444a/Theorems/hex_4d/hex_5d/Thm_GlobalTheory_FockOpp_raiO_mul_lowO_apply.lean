-- Prove2me | Theorems.hex_4d.hex_5d.Thm_GlobalTheory_FockOpp_raiO_mul_lowO_apply
-- name    : GlobalTheory.FockOpp.raiO_mul_lowO_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:48:21.162576+00:00
-- url     : https://prove2.me/theorems/4d5df8c4-b7b7-51b1-be00-13014abcee8f
-- title:
--   Fock Opp: rai O mul low O apply
-- statement:
--   The Fock Opp construction uses the rai O mul low O apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockSourceGlActionSymmetrisedOppositeSigns.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockSourceGlActionSymmetrisedOppositeSigns.lean#L13-L31

import Mathlib
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_f2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColDerApply
import Definitions.hex_81.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSourceGlActionSymmetrisedOppositeSigns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockOpp
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators

theorem GlobalTheory.FockOpp.raiO_mul_lowO_apply {D : D7} {a b : ℕ} (τ : D.what₂.Tau) (ε : Fin a → Bool) (ε' : Fin b → Bool)
    (h : ∀ i j, ε' i ≠ ε j) (i : Fin b) (j k : Fin a) (P : PolF D b a) :
    (raiO τ ε ε' i j * lowO τ ε ε' i k) P =
      -(X (τ, i, k) * pderiv (τ, i, j) P) - (if j = k then P else 0) := by sorry

-- Prove2me | Theorems.hex_7d.hex_65.Thm_GlobalTheory_T_etale_maximal_quotient_algebraic
-- name    : GlobalTheory.T.etale_maximal_quotient_algebraic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:18:29.215547+00:00
-- url     : https://prove2.me/theorems/7d654e1b-db59-4d44-9972-c4fa407a22e6
-- title:
--   T: etale maximal quotient algebraic
-- statement:
--   The T construction uses the etale maximal quotient algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleMaximalQuotientAlgebraicStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleMaximalQuotientAlgebraicStatement.lean#L5-L6

import Mathlib
import Definitions.hex_76.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMaximalQuotientAlgebraic
import Mathlib
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMaximalQuotientAlgebraicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etale_maximal_quotient_algebraic : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B], ¬ IsField B → ∀ (f : B), f ≠ 0 → ∀ (A' : Type) [CommRing A'] [Algebra B A'] [Algebra.Etale B A'] (M : MaximalSpectrum (FractionRing (Localization.Away (algebraMap B A' f)))), ∃ _ : Algebra (RatFunc k) (FractionRing (Localization.Away (algebraMap B A' f)) ⧸ M.asIdeal), Algebra.IsAlgebraic (RatFunc k) (FractionRing (Localization.Away (algebraMap B A' f)) ⧸ M.asIdeal) := by sorry

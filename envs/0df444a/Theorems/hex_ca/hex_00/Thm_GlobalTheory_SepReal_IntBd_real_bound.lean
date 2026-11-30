-- Prove2me | Theorems.hex_ca.hex_00.Thm_GlobalTheory_SepReal_IntBd_real_bound
-- name    : GlobalTheory.SepReal.IntBd.real_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:50:19.86014+00:00
-- url     : https://prove2.me/theorems/ca00004f-9e7a-5d98-ab18-46d18735efa6
-- title:
--   Int Bd: real bound
-- statement:
--   The Int Bd construction uses the real bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TranslateCoefficientIntegralBoundsOfUnitaryLaws.lean#L88-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TranslateCoefficientIntegralBoundsOfUnitaryLaws.lean#L88-L124

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_0d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientIntegralBoundsOfUnitaryLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.IntBd
variable {m : ℕ} {ε : Fin m → Bool}

theorem GlobalTheory.SepReal.IntBd.real_bound (n : ℕ) {x c s β : ℝ} (hc : 1 ≤ c) (hxc : c ≤ x) (hs : 0 < s) (hβ : 0 < β) (hsx : s ≤ β * x)
    (hβ2 : β ^ 2 ≤ (n : ℝ) + 1 + 2 * c ^ 2) :
    x ^ (-(40 * ((n : ℝ) + 1) ^ 2)) ≤
      (3 * ((n : ℝ) + 1)) ^ ((4 * (n : ℝ) ^ 2 + 1) / 2) * c ^ (-(2 * (n : ℝ) + 7)) * s ^ (-(4 * (n : ℝ) ^ 2 + 1)) := by sorry

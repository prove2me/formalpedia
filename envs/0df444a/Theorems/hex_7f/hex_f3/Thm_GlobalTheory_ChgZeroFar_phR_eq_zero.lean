-- Prove2me | Theorems.hex_7f.hex_f3.Thm_GlobalTheory_ChgZeroFar_phR_eq_zero
-- name    : GlobalTheory.ChgZeroFar.phR_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:35:52.41826+00:00
-- url     : https://prove2.me/theorems/7ff34c9e-27ba-5d91-9184-219dcf665137
-- title:
--   Chg Zero Far: ph R eq zero
-- statement:
--   The Chg Zero Far construction uses the ph R eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TruncatedPotentialVanishesFar.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TruncatedPotentialVanishesFar.lean#L14-L17

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialVanishesFar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.ChgZeroFar

theorem GlobalTheory.ChgZeroFar.phR_eq_zero : Hypotheses2 → HypothesesH → OnObj fun _ O _ T _ _ => ∀ c u σ (R : ℝ), 2 ≤ R → ∀ x, x ∉ (T.M c).Z σ → R ^ 3 ≤ (T.M c).r σ x → (T.F c).phR R u σ x = 0 := by sorry

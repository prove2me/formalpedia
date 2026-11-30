-- Prove2me | Theorems.hex_93.hex_d1.Thm_ReciprocityTheory_ChartRestriction_T1_lat_cp_eq_minpoly_pow
-- name    : ReciprocityTheory.ChartRestriction.T1.lat_cp_eq_minpoly_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:22.669464+00:00
-- url     : https://prove2.me/theorems/93d1a583-31e7-5cd2-a577-0200f108fefe
-- title:
--   T1: lat cp eq minpoly pow
-- statement:
--   The T1 construction uses the lat cp eq minpoly pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/Lattices/LatUnrCharA.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/Lattices/LatUnrCharA.lean#L62-L66

import Mathlib
import Definitions.hex_49.hex_83.Def_ReciprocityTheory_ReductiveGroups_Lattices_LatUnrCharA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.T1
open NumberField IsDedekindDomain Polynomial
variable {E : Type} [Field E] [NumberField E]

theorem ReciprocityTheory.ChartRestriction.T1.lat_cp_eq_minpoly_pow (θ : 𝓞 E) : ∃ r : ℕ, 1 ≤ r ∧ lat_cp θ = (minpoly ℤ θ) ^ r := by sorry

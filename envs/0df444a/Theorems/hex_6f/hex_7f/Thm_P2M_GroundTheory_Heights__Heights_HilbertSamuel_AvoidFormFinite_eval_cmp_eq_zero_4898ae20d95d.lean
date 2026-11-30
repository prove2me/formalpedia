-- Prove2me | Theorems.hex_6f.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_cmp_eq_zero_4898ae20d95d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_cmp_eq_zero_4898ae20d95d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:17:16.547127+00:00
-- url     : https://prove2.me/theorems/6f7fe55c-8018-5d4c-8ae7-f803b7291a8e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite eval cmp eq zero 4898ae20d95d: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite eval cmp eq zero 4898ae20d95d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite eval cmp eq zero 4898ae20d95d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite eval cmp eq zero 4898ae20d95d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L212-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L212-L232

import Mathlib
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_cmp_eq_zero_4898ae20d95d {S : Set (MRingOver ℂ ι)} (hS : ∀ s ∈ S, ∃ a, IsMultiHomog s a)
    {z : (Σ k, ι k) → ℂ} (hz : ∀ s ∈ S, eval z s = 0) {x : MRingOver ℂ ι} (hx : x ∈ Ideal.span S) :
    ∀ D : K → ℕ, eval z (cmp D x) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«eval_cmp_eq_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_cmp_eq_zero_4898ae20d95d

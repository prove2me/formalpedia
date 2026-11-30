-- Prove2me | Theorems.hex_98.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_spike_d6544e3e704f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_spike_d6544e3e704f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:12:41.791855+00:00
-- url     : https://prove2.me/theorems/98c43029-24f0-5cc3-a8c3-336f62f160e5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite eval spike d6544e3e704f: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite eval spike d6544e3e704f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite eval spike d6544e3e704f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite eval spike d6544e3e704f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L250-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L250-L256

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_spike_d6544e3e704f (j : ∀ k, ι k) (f : K → ℕ) (z : (Σ k, ι k) → ℂ) :
    eval z (monomial (spike j f) 1) = ∏ k, z ⟨k, j k⟩ ^ f k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«eval_spike» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_spike_d6544e3e704f

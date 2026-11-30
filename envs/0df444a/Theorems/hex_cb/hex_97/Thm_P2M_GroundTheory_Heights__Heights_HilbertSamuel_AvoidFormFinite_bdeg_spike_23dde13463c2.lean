-- Prove2me | Theorems.hex_cb.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_bdeg_spike_23dde13463c2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_bdeg_spike_23dde13463c2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:17:12.935466+00:00
-- url     : https://prove2.me/theorems/cb97f168-9837-5eec-972e-6a8cfc12adf1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite bdeg spike 23dde13463c2: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite bdeg spike 23dde13463c2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite bdeg spike 23dde13463c2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite bdeg spike 23dde13463c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L245-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L245-L248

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_bdeg_spike_23dde13463c2 (j : ∀ k, ι k) (f : K → ℕ) : bdeg (spike j f) = f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«bdeg_spike» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_bdeg_spike_23dde13463c2

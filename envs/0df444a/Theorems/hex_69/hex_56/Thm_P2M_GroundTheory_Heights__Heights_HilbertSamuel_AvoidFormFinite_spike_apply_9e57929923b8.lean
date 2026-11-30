-- Prove2me | Theorems.hex_69.hex_56.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_spike_apply_9e57929923b8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_spike_apply_9e57929923b8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:25:00.750054+00:00
-- url     : https://prove2.me/theorems/6956788e-e343-545a-a02e-d5a0ad7aeb61
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite spike apply 9e57929923b8: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite spike apply 9e57929923b8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite spike apply 9e57929923b8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite spike apply 9e57929923b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L240-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L240-L243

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
open Classical

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_spike_apply_9e57929923b8 (j : ∀ k, ι k) (f : K → ℕ) (p : Σ k, ι k) :
    spike j f p = if p.2 = j p.1 then f p.1 else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«spike_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_spike_apply_9e57929923b8

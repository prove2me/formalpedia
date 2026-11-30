-- Prove2me | Theorems.hex_94.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_weight_wt_15d1caae0e33
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_weight_wt_15d1caae0e33
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:16:20.210918+00:00
-- url     : https://prove2.me/theorems/94d45218-0604-5dbc-b911-6847aa23e18a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite weight wt 15d1caae0e33: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite weight wt 15d1caae0e33
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite weight wt 15d1caae0e33 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite weight wt 15d1caae0e33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L120-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L120-L126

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_weight_wt_15d1caae0e33 (m : (Σ k, ι k) →₀ ℕ) : Finsupp.weight wt m = bdeg m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«weight_wt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_weight_wt_15d1caae0e33

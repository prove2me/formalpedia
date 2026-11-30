-- Prove2me | Theorems.hex_b4.hex_52.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_bdeg_add_e8bd19d89a09
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_bdeg_add_e8bd19d89a09
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:10:33.527366+00:00
-- url     : https://prove2.me/theorems/b45265b6-0583-5f4e-9ef6-75437511d4d6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite bdeg add e8bd19d89a09: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite bdeg add e8bd19d89a09
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite bdeg add e8bd19d89a09 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite bdeg add e8bd19d89a09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L18-L20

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_bdeg_add_e8bd19d89a09 (m n : (Σ k, ι k) →₀ ℕ) : bdeg (m + n) = bdeg m + bdeg n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«bdeg_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_bdeg_add_e8bd19d89a09

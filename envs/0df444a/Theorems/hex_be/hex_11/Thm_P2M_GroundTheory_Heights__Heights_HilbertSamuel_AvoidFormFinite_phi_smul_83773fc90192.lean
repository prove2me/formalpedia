-- Prove2me | Theorems.hex_be.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_phi_smul_83773fc90192
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_phi_smul_83773fc90192
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:36.380958+00:00
-- url     : https://prove2.me/theorems/be11ecfd-f9a1-59ac-90c5-98dbd456120f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite phi smul 83773fc90192: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite phi smul 83773fc90192
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite phi smul 83773fc90192 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite phi smul 83773fc90192 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L454-L467
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L454-L467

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_phi_smul_83773fc90192 {G : MRingOver ℂ ι} {e : K → ℕ} (hG : IsMultiHomog G e) (N₀ : ℕ) (r : K → ℂ)
    (hr : ∀ k, r k ≠ 0) (w : (Σ k, ι k) → ℂ) :
    phi G e N₀ (fun p => r p.1 * w p) = phi G e N₀ w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«phi_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_phi_smul_83773fc90192

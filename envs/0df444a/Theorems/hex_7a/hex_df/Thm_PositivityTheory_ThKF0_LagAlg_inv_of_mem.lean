-- Prove2me | Theorems.hex_7a.hex_df.Thm_PositivityTheory_ThKF0_LagAlg_inv_of_mem
-- name    : PositivityTheory.ThKF0.LagAlg.inv_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:24.433236+00:00
-- url     : https://prove2.me/theorems/7adfaffe-47b2-5bf2-a698-60dbd7a6e0cb
-- title:
--   Lag Alg: inv of mem
-- statement:
--   The Lag Alg construction uses the inv of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/LagAlg.lean#L49-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/LagAlg.lean#L49-L71

import Definitions.hex_96.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOne
import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LagAlg
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.WeilM GlobalTheory.CompanionTheory.ThetaAvg
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.LagAlg
variable {F : Type} [Field F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKF0.LagAlg.inv_of_mem {R : Type} [CommRing R] [Algebra F R] [Invertible (2 : R)] (ψ : AddChar R ℂ)
    (S : Set ((κ → R) → ℂ)) (hS : ∀ w, ∀ φ ∈ S, schr ψ w φ ∈ S) (l : ((κ → R) → ℂ) →ₗ[ℂ] ℂ)
    (L : Submodule F ((κ → F) × (κ → F))) (hL : ∀ a ∈ L, ∀ b ∈ L, a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2)
    (hl : ∀ (t : R), ∀ w ∈ L, ∀ φ ∈ S, l (schr ψ (t • emb R w) φ) = l φ)
    (C D : Matrix κ κ F) (hCD : ∀ x, (C *ᵥ x, D *ᵥ x) ∈ L) (x : κ → R) :
    ∀ φ ∈ S, l (schr ψ (C.map (algebraMap F R) *ᵥ x, D.map (algebraMap F R) *ᵥ x) φ) = l φ := by sorry

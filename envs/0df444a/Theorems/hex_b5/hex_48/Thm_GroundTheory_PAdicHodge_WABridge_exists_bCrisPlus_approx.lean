-- Prove2me | Theorems.hex_b5.hex_48.Thm_GroundTheory_PAdicHodge_WABridge_exists_bCrisPlus_approx
-- name    : GroundTheory.PAdicHodge.WABridge.exists_bCrisPlus_approx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:48:16.22896+00:00
-- url     : https://prove2.me/theorems/b548204a-ae49-527f-a00d-cd575b61f49a
-- title:
--   WABridge: exists b Cris Plus approx
-- statement:
--   The WABridge construction uses the exists b Cris Plus approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracBridge.lean#L21-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracBridge.lean#L21-L184

import Mathlib
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
import Definitions.hex_a3.hex_9b.Def_GroundTheory_PAdicHodge_WAFracBridge
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_d1.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
set_option maxHeartbeats 4000000

theorem GroundTheory.PAdicHodge.WABridge.exists_bCrisPlus_approx {m : ℕ} (C : Matrix (Fin m) (Fin m) (AInf ℂ_[p] p))
    (y : Fin m → (𝓣).RobbaTilde)
    (hy : ∀ i, (frob ℂ_[p] p).tildeFrob (y i) =
      ∑ j, (p : (𝓣).RobbaTilde) * ainfTilde p (C i j) * y j) :
    (∀ (i : Fin m) (ρ : Set.Ioo (0 : ℝ) 1), ∃ z : (𝓣).RobbaExt ρ, (𝓣).ofRad ρ z = y i) ∧
    ∃ (b : Fin m → BCrisPlus ℂ_[p] p) (j₀ : Fin m → ℕ) (s : Fin m → ℕ → 𝔸)
      (c : Fin m → ACris ℂ_[p] p) (t : Fin m → ℕ → ACrisZero ℂ_[p] p),
      (∀ (i : Fin m) (ρ : Set.Ioo (0 : ℝ) 1) (hρ : (p : ℝ)⁻¹ < ρ) (z : (𝓣).RobbaExt ρ),
        (𝓣).ofRad ρ z = y i → iotaPlus ℂ_[p] p (b i) = iota p hρ z) ∧
      (∀ i, phiPlus ℂ_[p] p (b i) = ∑ j, (p : BCrisPlus ℂ_[p] p) * ainfToBCrisPlus p (C i j) * b j) ∧
      (∀ i N, ((t i N : ACrisZero ℂ_[p] p) : 𝔸) = (p : 𝔸) ^ j₀ i * s i N) ∧
      (∀ i N, ∃ d : ACris ℂ_[p] p,
        c i - algebraMap (ACrisZero ℂ_[p] p) (ACris ℂ_[p] p) (t i N) = (p : ACris ℂ_[p] p) ^ N * d) ∧
      (∀ i, b i = algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (c i) * pInv p ^ j₀ i) ∧
      (∀ i N (ρ' : Set.Ioo (0 : ℝ) 1) (hρ' : ((radTwo p : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ ρ')
        (z : (𝓣).RobbaExt ρ'), (𝓣).ofRad ρ' z = y i →
        ∀ r : Set.Ioc (0 : ℝ) (radTwo p), radA p ≤ r →
          (𝓣).extNorm (radTwo p) r ((𝓣).res hρ' z - awayToExt p (radTwo p) (s i N)) ≤
            radA p ^ N) := by sorry

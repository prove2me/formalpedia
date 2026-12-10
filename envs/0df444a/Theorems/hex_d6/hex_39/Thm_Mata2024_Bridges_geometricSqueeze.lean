-- Prove2me | Theorems.hex_d6.hex_39.Thm_Mata2024_Bridges_geometricSqueeze
-- name    : Mata2024.Bridges.geometricSqueeze
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:48:53.059652+00:00
-- url     : https://prove2.me/theorems/d6392cbe-f848-5ef3-96d0-10d0cae67d0b
-- title:
--   Contractive iteration between ordered continuation values
-- statement:
--   If the operator preserves the domain of the two bounds and their inequalities with the target, the gap contracts geometrically and both sequences converge to the target in supremum distance.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

private def halfDist {E : Type} (f g : ℝ → E → ℝ) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |f x i-g x i| else 0

theorem Mata2024.Bridges.geometricSqueeze {E : Type} (D : (ℝ → E → ℝ) → Prop)
    (G : (ℝ → E → ℝ) → (ℝ → E → ℝ))
    (v lo hi : ℝ → E → ℝ) (k : ℝ≥0∞) (hk : k < 1)
    (hlo : D lo) (hhi : D hi)
    (hd : (⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |lo x i-hi x i| else 0) < ⊤)
    (hlohi : ∀ x ≥ 0, ∀ i, lo x i ≤ v x i ∧ v x i ≤ hi x i)
    (hInv : ∀ f, D f → D (G f))
    (hLower : ∀ f, D f → (∀ x ≥ 0, ∀ i, f x i ≤ v x i) →
      ∀ x ≥ 0, ∀ i, G f x i ≤ v x i)
    (hUpper : ∀ h, D h → (∀ x ≥ 0, ∀ i, v x i ≤ h x i) →
      ∀ x ≥ 0, ∀ i, v x i ≤ G h x i)
    (hCon : ∀ f h, D f → D h →
      (⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |f x i-h x i| else 0) < ⊤ →
      (⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |G f x i-G h x i| else 0) ≤
        k*(⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |f x i-h x i| else 0))
    :
    let l := fun n : ℕ => G^[n] lo
    let h := fun n : ℕ => G^[n] hi
    (∀ n x, 0 ≤ x → ∀ i, l n x i ≤ v x i ∧ v x i ≤ h n x i) ∧
    (∀ n, (⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |l n x i-h n x i| else 0)
      ≤ k^n*(⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |lo x i-hi x i| else 0)) ∧
    Tendsto (fun n => ⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |l n x i-v x i| else 0) atTop (𝓝 0) ∧
    Tendsto (fun n => ⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |h n x i-v x i| else 0) atTop (𝓝 0) := by sorry

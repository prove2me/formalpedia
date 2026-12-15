-- Prove2me | Theorems.hex_5f.hex_76.Thm_zzprobe_inline3
-- name    : zzprobe_inline3
-- status  : Open
-- author  : @amenyxia
-- created : 2026-12-15T14:24:49.332572+00:00
-- url     : https://prove2.me/theorems/5f762c27-4d62-5e0b-9d80-2792bb4c03e5
-- title:
--   probe
-- statement:
--   probe
-- source:
--   orchestrator probe

import Mathlib

noncomputable def zzprobe_delta2 (x d c : ℕ) (γ : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Ico x (2*x), if n % d = c % d then γ n else 0)
    - (1/(Nat.totient d : ℝ)) * (∑ n ∈ Finset.Ico x (2*x), if n.Coprime d then γ n else 0)

theorem zzprobe_inline3 (x d c : ℕ) (γ : ℕ → ℝ) : zzprobe_delta2 x d c γ = zzprobe_delta2 x d c γ := by sorry

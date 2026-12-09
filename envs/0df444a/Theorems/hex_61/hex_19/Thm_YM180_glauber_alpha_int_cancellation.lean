-- Prove2me | Theorems.hex_61.hex_19.Thm_YM180_glauber_alpha_int_cancellation
-- name    : YM180.glauber_alpha_int_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:38:06.070182+00:00
-- url     : https://prove2.me/theorems/61193841-94ae-5668-97dc-60cf9d1aea7d
-- title:
--   Glauber alpha int cancellation
-- statement:
--   ============================================================================ Theorem 3: Exact Glauber Matrix-Identity Cancellation of alpha_int (Thm 3.1) c_lead * (D - a_int) + (m_term + a_int * c_lead) = c_lead * D + m_term ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM180.glauber_alpha_int_cancellation` from `src/lean/Core.lean` (`ARR-2026-4W6R86Q70Y8NZT8C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Disjoint 16-Link Star-Block (B_16) Heat-Bath Stein Contraction, Exact Low-Rank Witten-Laplacian Gaps, and Anisotropic Infinite-Volume Mass Gap Beyond the Single", AIRR.SCIENCE record ARR-2026-4W6R86Q70Y8NZT8C, https://airr.science/papers/ARR-2026-4W6R86Q70Y8NZT8C/ â€” src/lean/Core.lean#L162-L167

theorem YM180.glauber_alpha_int_cancellation (c_lead m_term a_int D : Nat) (h : a_int ≤ D) :
    c_lead * (D - a_int) + (m_term + a_int * c_lead) = c_lead * D + m_term := by sorry

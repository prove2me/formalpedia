-- Prove2me | Theorems.hex_55.hex_db.Thm_Sublemma_MO_mo_139793
-- name    : Sublemma.MO.mo_139793
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:09.571969+00:00
-- url     : https://prove2.me/theorems/55dbba26-d29e-5f29-8eac-ab1f37500616
-- title:
--   Twisted similarity preserves the twisted product up to conjugation
-- statement:
--   # Twisted similarity preserves the twisted product up to conjugation
--   The question studies matrices A with A conjugate(A) = ±I under the change
--   B = U⁻¹ A conjugate(U). The identity below holds for any group with an
--   involutive automorphism; matrix conjugation is one instance. In particular,
--   when A σ(A) is central it is unchanged by the transformation.
--
--   Source: https://mathoverflow.net/questions/139793
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/139793

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_139793 : ∀ (G : Type*) [Group G] (σ : G ≃* G),
    (∀ x, σ (σ x) = x) → ∀ a u : G,
    (u⁻¹*a*σ u) * σ (u⁻¹*a*σ u) = u⁻¹ * (a*σ a) * u := by sorry
end Sublemma.MO

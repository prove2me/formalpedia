-- Prove2me | Theorems.hex_ad.hex_64.Thm_Sublemma_MO_mo_458564
-- name    : Sublemma.MO.mo_458564
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:50.470369+00:00
-- url     : https://prove2.me/theorems/ad647493-94a8-5ba2-b8c2-65faf66f1b8e
-- title:
--   One generator for left ideals in the semisimple case
-- statement:
--   # One generator for left ideals in the semisimple case
--
--   Source: https://mathoverflow.net/questions/458564
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   The question asks about two generators for left ideals of simple
--   left Noetherian rings. For rings that are semisimple as left modules
--   over themselves, every left ideal has a single idempotent generator.
-- source:
--   https://mathoverflow.net/questions/458564

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_458564 : ∀ (R : Type*) [Ring R] [IsSemisimpleRing R] (I : Ideal R),
    ∃ e : R, e*e = e ∧ I = Ideal.span {e} := by sorry
end Sublemma.MO

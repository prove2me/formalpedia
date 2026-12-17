-- Prove2me | Theorems.hex_65.hex_2b.Thm_Sublemma_MO_mo_242067
-- name    : Sublemma.MO.mo_242067
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:36:33.628759+00:00
-- url     : https://prove2.me/theorems/652be35a-7d35-50fb-83a4-9ebc0940b385
-- title:
--   Characterizing the RSK correspondence
-- statement:
--   # Characterizing the RSK correspondence
--
--   Source: https://mathoverflow.net/questions/242067/characterizing-the-rsk-corespondance
--   Credit: @romechenko
-- source:
--   https://mathoverflow.net/questions/242067/characterizing-the-rsk-corespondance

import Mathlib
import Definitions.hex_4d.hex_0f.Def_Sublemma_Rem_mo_242067

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_242067 :
    (∀ (n : ℕ) (f : Correspondence), SatisfiesConditions n rightYamanouchi f →
      ∀ w ∈ words n, (f w).2 = (rsk w).2) ∧
    (∀ n : ℕ, (∀ f : Correspondence, SatisfiesConditions n rightYamanouchi f →
      ∀ w ∈ words n, f w = rsk w) ↔ n ≤ 2) ∧
    (∀ n : ℕ, (∀ f : Correspondence, SatisfiesConditions n leftYamanouchi f →
      ∀ w ∈ words n, (f w).2 = (rsk w).2) ↔ n ≤ 1) := by sorry
end Sublemma.MO

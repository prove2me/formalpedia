-- Prove2me | Theorems.hex_d6.hex_8f.Thm_ConantFreitagMubayiTerry2026_kwMul_add_left
-- name    : ConantFreitagMubayiTerry2026.kwMul_add_left
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:32:21.75434+00:00
-- url     : https://prove2.me/theorems/d68ffe43-33f5-548b-8e23-0080b950976c
-- title:
--   The Kantor-Williams multiplication is left additive
-- statement:
--   (x + x') * y = x * y + x' * y for the Kantor-Williams multiplication.
-- source:
--   G. Conant, J. Freitag, D. Mubayi and C. Terry, A solution to the Erdős-Evans-Welsh problem, arXiv:2612.09330v1 (2026), Section 2.4, proof of Lemma lem:KW

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem kwMul_add_left {F : Type} [Field F] {t : ℕ} (K : Fin t → Subfield F) (ω : Fin t → F)
    (x x' y : F) : kwMul K ω (x + x') y = kwMul K ω x y + kwMul K ω x' y := by sorry

end ConantFreitagMubayiTerry2026

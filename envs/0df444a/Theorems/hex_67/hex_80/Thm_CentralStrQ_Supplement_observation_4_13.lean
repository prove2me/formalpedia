-- Prove2me | Theorems.hex_67.hex_80.Thm_CentralStrQ_Supplement_observation_4_13
-- name    : CentralStrQ.Supplement.observation_4_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:23:14.745137+00:00
-- url     : https://prove2.me/theorems/67805146-ed0c-5a2c-b2a4-647fb7ac4105
-- title:
--   Observation 4.13 — $\mathrm{map}_{\sigma_1,\sigma_2}$ preserves the lexicographic order
-- statement:
--   Let $\sigma_1,\sigma_2\in\mathbb Z_{\ge2}$ with $\sigma_1\ge\sigma_2$ and let $k=\lceil\log_{\sigma_2}\sigma_1\rceil$. The alphabet mapping $\mathrm{map}_{\sigma_1,\sigma_2}$ (Definition 4.10) sends a symbol $x\in[0\,.\,.\,\sigma_1)$ to its base-$\sigma_2$ representation of length exactly $k$ (padded with leading zeros), and a string to the concatenation of the images of its symbols. Let $\prec$ denote the lexicographic order on strings, in which a proper prefix precedes its extensions.
--
--   For all strings $A,B\in[0\,.\,.\,\sigma_1)^*$ the following conditions are equivalent:
--
--   1. $A\prec B$;
--   2. $\mathrm{map}_{\sigma_1,\sigma_2}(A)\prec\mathrm{map}_{\sigma_1,\sigma_2}(B)$.
--
--   $$A\prec B\iff\mathrm{map}_{\sigma_1,\sigma_2}(A)\prec\mathrm{map}_{\sigma_1,\sigma_2}(B).$$
--
--   Since the codewords have a common length and their order agrees with the order of the encoded symbols, the alphabet reduction is order-preserving on strings; this lets lexicographic comparisons over $[0\,.\,.\,\sigma_1)$ be carried out on the images over $[0\,.\,.\,\sigma_2)$.
--
--   **Formalization Note** Strings are lists of natural numbers; $A\in[0\,.\,.\,\sigma_1)^*$ is `IsStr σ₁ A`. The order $\prec$ is Lean's lexicographic `<` on `List ℕ` (a proper prefix is smaller), and $\mathrm{map}_{\sigma_1,\sigma_2}$ on strings is the published `mapStr`, with $k$ = `Nat.clog σ₂ σ₁`.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Observation 4.13, p.25 (PDF p.26)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Observation 4.13, p.25 (PDF p.26): "Let σ1, σ2 ∈ Z≥2 be such that σ1 ≥ σ2. For every A, B ∈ [0..σ1)*, the following conditions are equivalent: 1. A ≺ B, 2. map_{σ1,σ2}(A) ≺ map_{σ1,σ2}(B) (Definition 4.10)."

**Formalization Note.** Strings are `List ℕ` with 1-based positions, `T ∈ [0..σ)^*` is `IsStr σ T`, `⌈log_{σ₂} σ₁⌉` is `Nat.clog σ₂ σ₁`. The order `≺` on strings is Lean's lexicographic `<` on lists (a proper prefix is smaller), the order of p.13 of the paper; `map_{σ₁,σ₂}` is the published `mapStr` (Definition 4.10). -/
theorem observation_4_13 (σ₁ σ₂ : ℕ) (h2 : 2 ≤ σ₂) (h12 : σ₂ ≤ σ₁) (A B : List ℕ)
    (hA : IsStr σ₁ A) (hB : IsStr σ₁ B) :
    A < B ↔ mapStr σ₁ σ₂ A < mapStr σ₁ σ₂ B := by sorry

end CentralStrQ.Supplement

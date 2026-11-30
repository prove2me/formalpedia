-- Prove2me | Theorems.hex_be.hex_61.Thm_CentralStrQ_Supplement_observation_4_22
-- name    : CentralStrQ.Supplement.observation_4_22
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:16:52.273316+00:00
-- url     : https://prove2.me/theorems/be6143d9-b821-5ef4-baf9-f9f80ec8493e
-- title:
--   Observation 4.22 — the extended alphabet mapping $\mathrm{extmap}_{\sigma_1,\sigma_2}$ preserves the lexicographic order
-- statement:
--   Let $\sigma_1,\sigma_2\in\mathbb Z_{\ge2}$ satisfy $\sigma_1\ge\sigma_2$. For all strings $A,B\in[0\,.\,.\,\sigma_1)^*$ (possibly empty), the following conditions are equivalent:
--
--   1. $A\prec B$;
--   2. $\mathrm{extmap}_{\sigma_1,\sigma_2}(A)\prec\mathrm{extmap}_{\sigma_1,\sigma_2}(B)$.
--
--   Here $\mathrm{extmap}_{\sigma_1,\sigma_2}$ is the extended alphabet mapping (Definition 4.21), which replaces each symbol $x\in[0\,.\,.\,\sigma_1)$ by the block $c^{k+1}\cdot 0\cdot \mathrm{map}_{\sigma_1,\sigma_2}(x)\cdot 0$ of length $\delta$, where $c=\sigma_2-1$ and $\mathrm{map}_{\sigma_1,\sigma_2}(x)$ is the $k$-digit base-$\sigma_2$ representation of $x$. The order $\prec$ is the lexicographic order on strings, in which a proper prefix is smaller than the longer string.
--
--   **Formalization Note.** Strings are lists of natural numbers and $A\in[0\,.\,.\,\sigma_1)^*$ means every symbol of $A$ is $<\sigma_1$ (`IsStr σ₁ A`); $\prec$ is Lean's lexicographic order `<` on `List ℕ`; $\mathrm{extmap}$ is the published definition `CentralStrQ.Supplement.extmap`.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Observation 4.22, p.29 (PDF p.30)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Observation 4.22, p.29 (PDF p.30): "Let σ1, σ2 ∈ Z≥2 satisfy σ1 ≥ σ2. For every A, B ∈ [0..σ1)∗, the following conditions are equivalent: 1. A ≺ B, 2. extmapσ1,σ2(A) ≺ extmapσ1,σ2(B) (Definition 4.21)."

**Formalization Note.** Strings are `List ℕ`, `A ∈ [0..σ₁)^*` is `IsStr σ₁ A`, and `≺` is Lean's lexicographic order `<` on lists (a proper prefix is smaller), the order of p.13. -/
theorem observation_4_22 (σ₁ σ₂ : ℕ) (h2 : 2 ≤ σ₂) (h12 : σ₂ ≤ σ₁) (A B : List ℕ)
    (hA : IsStr σ₁ A) (hB : IsStr σ₁ B) :
    A < B ↔ extmap σ₁ σ₂ A < extmap σ₁ σ₂ B := by sorry

end CentralStrQ.Supplement

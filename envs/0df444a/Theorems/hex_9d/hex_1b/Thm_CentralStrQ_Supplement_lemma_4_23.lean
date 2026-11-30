-- Prove2me | Theorems.hex_9d.hex_1b.Thm_CentralStrQ_Supplement_lemma_4_23
-- name    : CentralStrQ.Supplement.lemma_4_23
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:16:52.578836+00:00
-- url     : https://prove2.me/theorems/9d1b91f3-4151-562d-89a3-c406e3ded876
-- title:
--   Lemma 4.23 — suffix array of $\mathrm{extmap}_{\sigma_1,\sigma_2}(T_1)$: $\mathrm{SA}_{T_1}[i]=(\mathrm{SA}_{T_2}[\Delta+i]-1)/\delta+1$
-- statement:
--   Let $\sigma_1,\sigma_2\in\mathbb Z_{\ge2}$ with $\sigma_2\le\sigma_1$, let $k=\lceil\log_{\sigma_2}\sigma_1\rceil$ and $\delta=2k+3$, and let $T_1\in[0\,.\,.\,\sigma_1)^+$ be a nonempty string with $n=|T_1|$. Let $T_2=\mathrm{extmap}_{\sigma_1,\sigma_2}(T_1)\in[0\,.\,.\,\sigma_2)^+$ and $\Delta=|T_2|-|T_1|$. Then for every $i\in[1\,.\,.\,|T_1|]$,
--
--   $$\mathrm{SA}_{T_1}[i]=\frac{\mathrm{SA}_{T_2}[\Delta+i]-1}{\delta}+1.$$
--
--   Here $\mathrm{extmap}_{\sigma_1,\sigma_2}$ is the extended alphabet mapping (Definition 4.21), which replaces each symbol $x\in[0\,.\,.\,\sigma_1)$ by the block $c^{k+1}\cdot 0\cdot \mathrm{map}_{\sigma_1,\sigma_2}(x)\cdot 0$ of length $\delta$, where $c=\sigma_2-1$ and $\mathrm{map}_{\sigma_1,\sigma_2}(x)$ is the $k$-digit base-$\sigma_2$ representation of $x$. In words: the last $|T_1|$ entries of the suffix array of $T_2$ are exactly the block-start positions $(p-1)\delta+1$, in the same order as the suffixes of $T_1$.
--
--   **Formalization Note.** Strings are lists of natural numbers, $T\in[0\,.\,.\,\sigma)^*$ means every symbol is $<\sigma$, positions are 1-based, and $\lceil\log_{\sigma_2}\sigma_1\rceil$ is `Nat.clog σ₂ σ₁`. The arrays are the published platform definitions (`SA`, `ISA`, `LCP`, `PLCP`, `Phi`, `PhiInv`, `LF`, `LFinv`, `extmap`). The right-hand side is evaluated over $\mathbb Q$ (rational division, as printed); the statement thus also asserts that the division is exact.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 4.23, p.29 (PDF p.30)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 4.23, p.29 (PDF p.30): "Let σ1, σ2 ∈ Z≥2 be such that σ1 ≥ σ2. Let T1 ∈ [0..σ1)+. For every i ∈ [1..|T1|], it holds SAT1[i] = (SAT2[∆+i] − 1)/δ + 1, where T2 = extmapσ1,σ2(T1) ∈ [0..σ2)+ (Definition 4.21), ∆ = |T2| − |T1|, k = ⌈logσ2 σ1⌉, and δ = 2k + 3."

**Formalization Note.** Strings are `List ℕ`, `T ∈ [0..σ)^*` is `IsStr σ T`, positions are 1-based. `δ = 2⌈log_{σ₂} σ₁⌉ + 3` with `⌈log_{σ₂} σ₁⌉ = Nat.clog σ₂ σ₁`; `T₂ = extmap_{σ₁,σ₂}(…)` is the published `extmap` (Definition 4.21). `SA` is the published suffix array (Definition 3.11). The division is stated over `ℚ`, as printed (the identity in particular asserts that it is exact). -/
theorem lemma_4_23 (σ₁ σ₂ : ℕ) (h2 : 2 ≤ σ₂) (h12 : σ₂ ≤ σ₁) (T₁ : List ℕ) (hne : T₁ ≠ [])
    (hT : IsStr σ₁ T₁) :
    ∀ i : ℕ, 1 ≤ i → i ≤ T₁.length →
      (SA T₁ i : ℚ) =
        ((SA (extmap σ₁ σ₂ T₁) ((extmap σ₁ σ₂ T₁).length - T₁.length + i) : ℚ) - 1) /
          (2 * Nat.clog σ₂ σ₁ + 3) + 1 := by sorry

end CentralStrQ.Supplement

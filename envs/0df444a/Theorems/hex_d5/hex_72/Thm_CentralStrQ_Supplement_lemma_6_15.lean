-- Prove2me | Theorems.hex_d5.hex_72.Thm_CentralStrQ_Supplement_lemma_6_15
-- name    : CentralStrQ.Supplement.lemma_6_15
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:16:55.02698+00:00
-- url     : https://prove2.me/theorems/d572dabd-7598-5df8-a372-bbe345040e42
-- title:
--   Lemma 6.15 — $\mathrm{LF}^{-1}_{T_1}[i]$ equals $\delta$ applications of $\mathrm{LF}^{-1}_{T_2}$ to $\Delta+i$, minus $\Delta$
-- statement:
--   Let $\sigma_1,\sigma_2\in\mathbb Z_{\ge2}$ with $\sigma_2\le\sigma_1$, let $k=\lceil\log_{\sigma_2}\sigma_1\rceil$ and $\delta=2k+3$, and let $T_1\in[0\,.\,.\,\sigma_1)^+$ be a nonempty string with $n=|T_1|$. Let $T_2=\mathrm{extmap}_{\sigma_1,\sigma_2}(T_1)\in[0\,.\,.\,\sigma_2)^{\delta n}$ and $\Delta=|T_2|-n=(\delta-1)n$. For every $i\in[1\,.\,.\,n]$ put $q_0=\Delta+i$ and $q_h=\mathrm{LF}^{-1}_{T_2}[q_{h-1}]$ for $h\in[1\,.\,.\,\delta]$. Then
--
--   $$\mathrm{LF}^{-1}_{T_1}[i]=q_\delta-\Delta.$$
--
--   Here $\mathrm{extmap}_{\sigma_1,\sigma_2}$ is the extended alphabet mapping (Definition 4.21), which replaces each symbol $x\in[0\,.\,.\,\sigma_1)$ by the block $c^{k+1}\cdot 0\cdot \mathrm{map}_{\sigma_1,\sigma_2}(x)\cdot 0$ of length $\delta$, where $c=\sigma_2-1$ and $\mathrm{map}_{\sigma_1,\sigma_2}(x)$ is the $k$-digit base-$\sigma_2$ representation of $x$. Here $\mathrm{LF}^{-1}_T$ is the inverse of the last-to-first permutation (Definition 3.17): with $j=\mathrm{SA}_T[i]$, $\mathrm{LF}^{-1}_T[i]=\mathrm{SA}^{-1}_T[j+1]$ if $j<|T|$ and $\mathrm{SA}^{-1}_T[1]$ otherwise.
--
--   **Formalization Note.** Strings are lists of natural numbers, $T\in[0\,.\,.\,\sigma)^*$ means every symbol is $<\sigma$, positions are 1-based, and $\lceil\log_{\sigma_2}\sigma_1\rceil$ is `Nat.clog σ₂ σ₁`. The arrays are the published platform definitions (`SA`, `ISA`, `LCP`, `PLCP`, `Phi`, `PhiInv`, `LF`, `LFinv`, `extmap`). $q_\delta$ is the $\delta$-fold iterate `(LFinv T₂)^[δ]` at $\Delta+i$ with $\Delta$ written as $|T_2|-|T_1|$; the equation is stated over $\mathbb Z$.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 6.15, pp.65–66 (PDF pp.66–67)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 6.15, pp.65–66 (PDF pp.66–67): "Let σ1, σ2 ∈ Z≥2 satisfy σ2 ≤ σ1, and let T1 ∈ [0..σ1)+. Denote n = |T1|, k = ⌈logσ2 σ1⌉, δ = 2k + 3, T2 = extmapσ1,σ2(T1) ∈ [0..σ2)δn (Definition 4.21), and ∆ = |T2| − n = (δ−1)n. For every i ∈ [1..n], denote q0 = ∆ + i and, for every h ∈ [1..δ], denote qh = LF−1T2[qh−1]. Then, it holds (see Definition 3.17) LF−1T1[i] = qδ − ∆."

**Formalization Note.** Strings are `List ℕ`, `T ∈ [0..σ)^*` is `IsStr σ T`, positions are 1-based. `δ = 2⌈log_{σ₂} σ₁⌉ + 3` with `⌈log_{σ₂} σ₁⌉ = Nat.clog σ₂ σ₁`; `T₂ = extmap_{σ₁,σ₂}(…)` is the published `extmap` (Definition 4.21). `LF⁻¹` is the published `LFinv` (Definition 3.17); `q_δ` is the `δ`-fold iterate `(LF⁻¹_{T₂})^[δ]` applied to `q₀ = ∆ + i`, with `∆ = |T₂| − |T₁|`; the equation is stated over `ℤ`. -/
theorem lemma_6_15 (σ₁ σ₂ : ℕ) (h2 : 2 ≤ σ₂) (h12 : σ₂ ≤ σ₁) (T₁ : List ℕ) (hne : T₁ ≠ [])
    (hT : IsStr σ₁ T₁) :
    ∀ i : ℕ, 1 ≤ i → i ≤ T₁.length →
      (LFinv T₁ i : ℤ) =
        ((LFinv (extmap σ₁ σ₂ T₁))^[(2 * Nat.clog σ₂ σ₁ + 3)] ((extmap σ₁ σ₂ T₁).length - T₁.length + i) : ℤ) -
          ((extmap σ₁ σ₂ T₁).length - T₁.length : ℕ) := by sorry

end CentralStrQ.Supplement

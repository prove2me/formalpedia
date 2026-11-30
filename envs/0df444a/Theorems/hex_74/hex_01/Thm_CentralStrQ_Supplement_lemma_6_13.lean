-- Prove2me | Theorems.hex_74.hex_01.Thm_CentralStrQ_Supplement_lemma_6_13
-- name    : CentralStrQ.Supplement.lemma_6_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:16:53.66129+00:00
-- url     : https://prove2.me/theorems/74010e3e-7108-5209-9ac2-f2ba1ad2c99f
-- title:
--   Lemma 6.13 — $\mathrm{LF}_{T_1}[i]$ equals $\delta$ applications of $\mathrm{LF}_{T_2}$ to $\Delta+i$, minus $\Delta$
-- statement:
--   Let $\sigma_1,\sigma_2\in\mathbb Z_{\ge2}$ with $\sigma_2\le\sigma_1$, let $k=\lceil\log_{\sigma_2}\sigma_1\rceil$ and $\delta=2k+3$, and let $T_1\in[0\,.\,.\,\sigma_1)^+$ be a nonempty string with $n=|T_1|$. Let $T_2=\mathrm{extmap}_{\sigma_1,\sigma_2}(T_1)\in[0\,.\,.\,\sigma_2)^{\delta n}$ and $\Delta=|T_2|-n=(\delta-1)n$. For every $i\in[1\,.\,.\,n]$ put $q_0=\Delta+i$ and $q_h=\mathrm{LF}_{T_2}[q_{h-1}]$ for $h\in[1\,.\,.\,\delta]$. Then
--
--   $$\mathrm{LF}_{T_1}[i]=q_\delta-\Delta.$$
--
--   Here $\mathrm{extmap}_{\sigma_1,\sigma_2}$ is the extended alphabet mapping (Definition 4.21), which replaces each symbol $x\in[0\,.\,.\,\sigma_1)$ by the block $c^{k+1}\cdot 0\cdot \mathrm{map}_{\sigma_1,\sigma_2}(x)\cdot 0$ of length $\delta$, where $c=\sigma_2-1$ and $\mathrm{map}_{\sigma_1,\sigma_2}(x)$ is the $k$-digit base-$\sigma_2$ representation of $x$. Here $\mathrm{LF}_T$ is the last-to-first mapping of Definition 3.16: $\mathrm{LF}_T[i]=\mathrm{SA}^{-1}_T[\mathrm{SA}_T[i]-1]$ if $\mathrm{SA}_T[i]>1$, and $\mathrm{LF}_T[i]=\mathrm{SA}^{-1}_T[|T|]$ otherwise.
--
--   **Formalization Note.** Strings are lists of natural numbers, $T\in[0\,.\,.\,\sigma)^*$ means every symbol is $<\sigma$, positions are 1-based, and $\lceil\log_{\sigma_2}\sigma_1\rceil$ is `Nat.clog σ₂ σ₁`. The arrays are the published platform definitions (`SA`, `ISA`, `LCP`, `PLCP`, `Phi`, `PhiInv`, `LF`, `LFinv`, `extmap`). $q_\delta$ is the $\delta$-fold iterate `(LF T₂)^[δ]` at $\Delta+i$ with $\Delta$ written as $|T_2|-|T_1|$; the equation is stated over $\mathbb Z$.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 6.13, p.64 (PDF p.65)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 6.13, p.64 (PDF p.65): "Let σ1, σ2 ∈ Z≥2 satisfy σ2 ≤ σ1, and let T1 ∈ [0..σ1)+. Denote n = |T1|, k = ⌈logσ2 σ1⌉, δ = 2k + 3, T2 = extmapσ1,σ2(T1) ∈ [0..σ2)δn (Definition 4.21), and ∆ = |T2| − n = (δ−1)n. For every i ∈ [1..n], denote q0 = ∆ + i and, for every h ∈ [1..δ], denote qh = LFT2[qh−1]. Then, it holds (see Definition 3.16) LFT1[i] = qδ − ∆."

**Formalization Note.** Strings are `List ℕ`, `T ∈ [0..σ)^*` is `IsStr σ T`, positions are 1-based. `δ = 2⌈log_{σ₂} σ₁⌉ + 3` with `⌈log_{σ₂} σ₁⌉ = Nat.clog σ₂ σ₁`; `T₂ = extmap_{σ₁,σ₂}(…)` is the published `extmap` (Definition 4.21). `LF` is the published `LF` (Definition 3.16); `q_δ` is the `δ`-fold iterate `(LF_{T₂})^[δ]` applied to `q₀ = ∆ + i`, with `∆ = |T₂| − |T₁|`; the equation `LF_{T₁}[i] = q_δ − ∆` is stated over `ℤ`. -/
theorem lemma_6_13 (σ₁ σ₂ : ℕ) (h2 : 2 ≤ σ₂) (h12 : σ₂ ≤ σ₁) (T₁ : List ℕ) (hne : T₁ ≠ [])
    (hT : IsStr σ₁ T₁) :
    ∀ i : ℕ, 1 ≤ i → i ≤ T₁.length →
      (LF T₁ i : ℤ) =
        ((LF (extmap σ₁ σ₂ T₁))^[(2 * Nat.clog σ₂ σ₁ + 3)] ((extmap σ₁ σ₂ T₁).length - T₁.length + i) : ℤ) -
          ((extmap σ₁ σ₂ T₁).length - T₁.length : ℕ) := by sorry

end CentralStrQ.Supplement

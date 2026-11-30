-- Prove2me | Theorems.hex_50.hex_ee.Thm_CentralStrQ_Supplement_lemma_6_9
-- name    : CentralStrQ.Supplement.lemma_6_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:16:50.381024+00:00
-- url     : https://prove2.me/theorems/50ee2fe0-482b-57d8-8c45-4a5b2aa5cb82
-- title:
--   Lemma 6.9 — $\Phi^{-1}_{T_1}$ from $\Phi^{-1}_{T_2}$ for $T_2=\mathrm{extmap}_{\sigma_1,\sigma_2}(T_1 0)$
-- statement:
--   Let $\sigma_1,\sigma_2\in\mathbb Z_{\ge2}$ with $\sigma_2\le\sigma_1$, let $k=\lceil\log_{\sigma_2}\sigma_1\rceil$ and $\delta=2k+3$, and let $T_1\in[0\,.\,.\,\sigma_1)^+$ be a nonempty string with $n=|T_1|$. Let $T_2=\mathrm{extmap}_{\sigma_1,\sigma_2}(T_1 0)\in[0\,.\,.\,\sigma_2)^{\delta(|T_1|+1)}$, where $T_10$ is $T_1$ with the symbol $0$ appended. For any $j\in[1\,.\,.\,|T_1|]$ let $q=\Phi^{-1}_{T_2}[(j-1)\delta+1]$ and $q_{\min}=\Phi^{-1}_{T_2}[\delta|T_1|+1]$. Then
--
--   $$\Phi^{-1}_{T_1}[j]=\begin{cases}(q-1)/\delta+1 & \text{if } q\ne|T_2|,\\ (q_{\min}-1)/\delta+1 & \text{otherwise.}\end{cases}$$
--
--   Here $\mathrm{extmap}_{\sigma_1,\sigma_2}$ is the extended alphabet mapping (Definition 4.21), which replaces each symbol $x\in[0\,.\,.\,\sigma_1)$ by the block $c^{k+1}\cdot 0\cdot \mathrm{map}_{\sigma_1,\sigma_2}(x)\cdot 0$ of length $\delta$, where $c=\sigma_2-1$ and $\mathrm{map}_{\sigma_1,\sigma_2}(x)$ is the $k$-digit base-$\sigma_2$ representation of $x$. Here $\Phi^{-1}_T$ is the (cyclic) lexicographic successor array of Definition 3.19: $\Phi^{-1}_T[\mathrm{SA}_T[i]]=\mathrm{SA}_T[i+1]$ for $i<|T|$ and $\Phi^{-1}_T[\mathrm{SA}_T[|T|]]=\mathrm{SA}_T[1]$.
--
--   **Formalization Note.** Strings are lists of natural numbers, $T\in[0\,.\,.\,\sigma)^*$ means every symbol is $<\sigma$, positions are 1-based, and $\lceil\log_{\sigma_2}\sigma_1\rceil$ is `Nat.clog σ₂ σ₁`. The arrays are the published platform definitions (`SA`, `ISA`, `LCP`, `PLCP`, `Phi`, `PhiInv`, `LF`, `LFinv`, `extmap`). $T_10$ is `T₁ ++ [0]`. Both cases are stated over $\mathbb Q$ (rational division, as printed).
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 6.9, p.61 (PDF p.62)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 6.9, p.61 (PDF p.62): "Let σ1, σ2 ∈ Z≥2 satisfy σ2 ≤ σ1, and let T1 ∈ [0..σ1)+. Denote δ = 2⌈logσ2 σ1⌉ + 3 and T2 = extmapσ1,σ2(T1 0) ∈ [0..σ2)δ(|T1|+1) (Definition 4.21). For any j ∈ [1..|T1|], let q = Φ−1T2[(j−1)δ+1] and qmin = Φ−1T2[δ|T1|+1]. Then, it holds (see Definition 3.19) Φ−1T1[j] = (q−1)/δ+1 if q ≠ |T2|, (qmin−1)/δ+1 otherwise."

**Formalization Note.** Strings are `List ℕ`, `T ∈ [0..σ)^*` is `IsStr σ T`, positions are 1-based. `δ = 2⌈log_{σ₂} σ₁⌉ + 3` with `⌈log_{σ₂} σ₁⌉ = Nat.clog σ₂ σ₁`; `T₂ = extmap_{σ₁,σ₂}(…)` is the published `extmap` (Definition 4.21). Here `T₂ = extmap(T₁ ++ [0])` (the string `T₁0`). `Φ⁻¹` is the published `PhiInv` (Definition 3.19). The two cases are stated with rational division, as printed. -/
theorem lemma_6_9 (σ₁ σ₂ : ℕ) (h2 : 2 ≤ σ₂) (h12 : σ₂ ≤ σ₁) (T₁ : List ℕ) (hne : T₁ ≠ [])
    (hT : IsStr σ₁ T₁) :
    ∀ j : ℕ, 1 ≤ j → j ≤ T₁.length →
      (PhiInv T₁ j : ℚ) =
        if PhiInv (extmap σ₁ σ₂ (T₁ ++ [0])) ((j - 1) * (2 * Nat.clog σ₂ σ₁ + 3) + 1) ≠ (extmap σ₁ σ₂ (T₁ ++ [0])).length
        then ((PhiInv (extmap σ₁ σ₂ (T₁ ++ [0])) ((j - 1) * (2 * Nat.clog σ₂ σ₁ + 3) + 1) : ℚ) - 1) / (2 * Nat.clog σ₂ σ₁ + 3) + 1
        else ((PhiInv (extmap σ₁ σ₂ (T₁ ++ [0])) ((2 * Nat.clog σ₂ σ₁ + 3) * T₁.length + 1) : ℚ) - 1) / (2 * Nat.clog σ₂ σ₁ + 3) + 1 := by sorry

end CentralStrQ.Supplement

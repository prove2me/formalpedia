-- Prove2me | Theorems.hex_91.hex_b6.Thm_CentralStrQ_Supplement_lemma_6_7
-- name    : CentralStrQ.Supplement.lemma_6_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:16:51.558138+00:00
-- url     : https://prove2.me/theorems/91b69e0e-8383-5a59-8326-bcec2974178c
-- title:
--   Lemma 6.7 — $\Phi_{T_1}$ from $\Phi_{T_2}$ for $T_2=\mathrm{extmap}_{\sigma_1,\sigma_2}(T_1)$
-- statement:
--   Let $\sigma_1,\sigma_2\in\mathbb Z_{\ge2}$ with $\sigma_2\le\sigma_1$, let $k=\lceil\log_{\sigma_2}\sigma_1\rceil$ and $\delta=2k+3$, and let $T_1\in[0\,.\,.\,\sigma_1)^+$ be a nonempty string with $n=|T_1|$. Let $T_2=\mathrm{extmap}_{\sigma_1,\sigma_2}(T_1)\in[0\,.\,.\,\sigma_2)^+$. For any $j\in[1\,.\,.\,|T_1|]$ let $q=\Phi_{T_2}[(j-1)\delta+1]$ and $q_{\max}=\Phi_{T_2}[|T_2|]$. Then
--
--   $$\Phi_{T_1}[j]=\begin{cases}(q-1)/\delta+1 & \text{if } q\equiv 1 \pmod{\delta},\\ (q_{\max}-1)/\delta+1 & \text{otherwise.}\end{cases}$$
--
--   Here $\mathrm{extmap}_{\sigma_1,\sigma_2}$ is the extended alphabet mapping (Definition 4.21), which replaces each symbol $x\in[0\,.\,.\,\sigma_1)$ by the block $c^{k+1}\cdot 0\cdot \mathrm{map}_{\sigma_1,\sigma_2}(x)\cdot 0$ of length $\delta$, where $c=\sigma_2-1$ and $\mathrm{map}_{\sigma_1,\sigma_2}(x)$ is the $k$-digit base-$\sigma_2$ representation of $x$. Here $\Phi_T$ is the (cyclic) lexicographic predecessor array of Definition 3.18: $\Phi_T[\mathrm{SA}_T[i]]=\mathrm{SA}_T[i-1]$ for $i>1$ and $\Phi_T[\mathrm{SA}_T[1]]=\mathrm{SA}_T[|T|]$.
--
--   **Formalization Note.** Strings are lists of natural numbers, $T\in[0\,.\,.\,\sigma)^*$ means every symbol is $<\sigma$, positions are 1-based, and $\lceil\log_{\sigma_2}\sigma_1\rceil$ is `Nat.clog σ₂ σ₁`. The arrays are the published platform definitions (`SA`, `ISA`, `LCP`, `PLCP`, `Phi`, `PhiInv`, `LF`, `LFinv`, `extmap`). Both cases are stated over $\mathbb Q$ (rational division, as printed); $q\equiv1\pmod\delta$ is `q % δ = 1`.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 6.7, pp.59–60 (PDF pp.60–61)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 6.7, pp.59–60 (PDF pp.60–61): "Let σ1, σ2 ∈ Z≥2 be such that σ1 ≥ σ2, and let T1 ∈ [0..σ1)+. Denote T2 = extmapσ1,σ2(T1) ∈ [0..σ2)+ (Definition 4.21) and δ = 2⌈logσ2 σ1⌉ + 3. Consider any j ∈ [1..|T1|] and let q = ΦT2[(j−1)δ+1] and qmax = ΦT2[|T2|] (see Definition 3.18). Then, ΦT1[j] = (q−1)/δ+1 if q ≡ 1 (mod δ), (qmax−1)/δ+1 otherwise."

**Formalization Note.** Strings are `List ℕ`, `T ∈ [0..σ)^*` is `IsStr σ T`, positions are 1-based. `δ = 2⌈log_{σ₂} σ₁⌉ + 3` with `⌈log_{σ₂} σ₁⌉ = Nat.clog σ₂ σ₁`; `T₂ = extmap_{σ₁,σ₂}(…)` is the published `extmap` (Definition 4.21). `Φ` is the published `Phi` (Definition 3.18). The two cases are stated with rational division, as printed (`q ≡ 1 (mod δ)` is `q % δ = 1`). -/
theorem lemma_6_7 (σ₁ σ₂ : ℕ) (h2 : 2 ≤ σ₂) (h12 : σ₂ ≤ σ₁) (T₁ : List ℕ) (hne : T₁ ≠ [])
    (hT : IsStr σ₁ T₁) :
    ∀ j : ℕ, 1 ≤ j → j ≤ T₁.length →
      (Phi T₁ j : ℚ) =
        if Phi (extmap σ₁ σ₂ T₁) ((j - 1) * (2 * Nat.clog σ₂ σ₁ + 3) + 1) % (2 * Nat.clog σ₂ σ₁ + 3) = 1
        then ((Phi (extmap σ₁ σ₂ T₁) ((j - 1) * (2 * Nat.clog σ₂ σ₁ + 3) + 1) : ℚ) - 1) / (2 * Nat.clog σ₂ σ₁ + 3) + 1
        else ((Phi (extmap σ₁ σ₂ T₁) (extmap σ₁ σ₂ T₁).length : ℚ) - 1) / (2 * Nat.clog σ₂ σ₁ + 3) + 1 := by sorry

end CentralStrQ.Supplement

-- Prove2me | Theorems.hex_a6.hex_a6.Thm_CentralStrQ_Supplement_lemma_7_12
-- name    : CentralStrQ.Supplement.lemma_7_12
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:58:02.399827+00:00
-- url     : https://prove2.me/theorems/a6a624a6-021c-4205-b990-c62cdd7c1bd1
-- title:
--   Lemma 7.12 — $\Phi$ at nonperiodic positions via prefix special predecessor on $A_{\mathrm{str}}$
-- statement:
--   Let $T\in\Sigma^n$ be a text whose last symbol $T[n]$ does not occur in $T[1\,.\,.\,n)$, let $\tau\in[1\,.\,.\,\lfloor n/2\rfloor]$, and let $\mathsf S$ be a $\tau$-synchronizing set of $T$ (Definition 3.40). Denote $n_{\mathsf S}=|\mathsf S|$ and $(s_h)_{h\in[1\,.\,.\,n_{\mathsf S}]}=\mathrm{LexSorted}(\mathsf S,T)$ (the elements of $\mathsf S$ sorted by the lexicographic order of the suffixes starting there). Let $A_{\mathrm{str}}[1\,.\,.\,n_{\mathsf S}]$ be the sequence of strings
--   $$A_{\mathrm{str}}[h]=\overline{X_h},\qquad X_h=T^\infty[s_h-\tau\,.\,.\,s_h+2\tau),$$
--   where $\overline{Y}$ is the reversal of $Y$ and $T^\infty$ is the infinite power of $T$. Here $\mathsf R(\tau,T)$ is the set of $\tau$-periodic positions (Definition 3.38), and $\mathcal D(\tau,T,\mathsf S)=\{T[j\,.\,.\,\mathrm{succ}_{\mathsf S}(j)+2\tau) : j\in[1\,.\,.\,n-3\tau+2]\setminus\mathsf R(\tau,T)\}$ is the set of distinguishing prefixes (Definition 4.33).
--
--   Let $A_{\mathsf S}[h]=s_h$. Let $j\in[1\,.\,.\,n-3\tau+2]\setminus\mathsf R(\tau,T)$, $s=\mathrm{succ}_{\mathsf S}(j)=\min\{x\in\mathsf S: x\ge j\}$ and $\delta_{\mathrm{text}}=s-j$, and assume that $\mathrm{SA}^{-1}_T[j]\ne \mathrm{RangeBeg}(T[j\,.\,.\,j+3\tau-1),T)+1$. Then, letting $i\in[1\,.\,.\,n_{\mathsf S}]$ be such that $s_i=s$,
--   $$\Phi_T[j]=A_{\mathsf S}\big[\text{prefix-special-pred}_{A_{\mathrm{str}}}(i,\delta_{\mathrm{text}}+2\tau)\big]-\delta_{\mathrm{text}}.$$
--   In particular, the prefix special predecessor is finite. Here $\Phi_T[j]$ is the starting position of the suffix preceding $T[j\,.\,.\,n]$ in lexicographic order (Definition 3.18).
--
--   **Formalization Note.** Strings are lists of natural numbers with 1-based positions. The overlines (reversals), lost in the text layer of the manuscript, are restored as on the rendered page. "The unique $D\in\mathcal D(\tau,T,\mathsf S)$ that is a prefix of …" is formalized by the two hypotheses $D\in\mathcal D(\tau,T,\mathsf S)$ and "$D$ is a prefix of …". The notions are the published platform definitions (`IsSyncSet`, `periodicPositions`, `sAt`, `distPrefixes`, `succSet`, `syncStrings`, `rangeBeg`, `SA`, `ISA`, `BWT`, `LF`, `LFinv`, `Phi`, prefix queries). The value of the prefix special predecessor is asserted to be a finite index $i'$, with $\Phi_T[j]=s_{i'}-\delta_{\mathrm{text}}$ over $\mathbb Z$.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 7.12, pp.85–86 (PDF pp.86–87)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_a5.hex_c0.Def_CentralStrQ_SyncSet
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays
import Definitions.hex_ec.hex_d2.Def_CentralStrQ_Supplement_PrefixQueries
import Definitions.hex_d5.hex_40.Def_CentralStrQ_LCPProfile
import Definitions.hex_76.hex_46.Def_CentralStrQ_Supp7_SyncStrings

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 7.12, pp.85–86 (PDF pp.86–87): "Let T ∈ Σⁿ, τ ∈ [1..⌊n/2⌋], and assume that T[n] does not occur in T[1..n). Let S be a τ-synchronizing set of T (Definition 3.40). Denote nS = |S| and (si) = LexSorted(S, T) (Definition 3.14). Let AS[1..nS] and Astr[1..nS] be defined by AS[i] = si, Astr[i] = X̄i, where Xi = T∞[si − τ..si + 2τ). Let j ∈ [1..n − 3τ + 2] \ R(τ, T) (see Definition 3.38). Denote s = succS(j) (Definition 4.32) and δtext = s − j. Assume that SA⁻¹T[j] ≠ RangeBeg(T[j..j + 3τ − 1), T) + 1 (see Definitions 3.1 and 3.12). Then, letting i ∈ [1..nS] be such that si = s, it holds ΦT[j] = AS[prefix-special-predAstr(i, δtext + 2τ)] − δtext."

**Formalization Note.** Strings are `List ℕ` with 1-based positions (`T[j]` is entry `j − 1`), `n = |T|`. "`T[n]` does not occur in `T[1..n)`" is `∀ j ∈ [1..n), T[j] ≠ T[n]`. `IsSyncSet τ T S` is the published τ-synchronizing set predicate (Definition 3.40), `R(τ, T)` is `periodicPositions τ T` (Definition 3.38), `LexSorted(S, T)` and `s_i` are `lexSorted`, `sAt` (Definition 3.14; `A_S[i] = s_i` is written `sAt T S i`). `D(τ, T, S)`, `succ_S` and `A_str[i] = rev(T^∞[s_i − τ..s_i + 2τ))` are the published `distPrefixes`, `succSet`, `syncStrings` (definition `CentralStrQ_Supp7_SyncStrings`). The text layer of the manuscript drops the overlines: `A_str[i]` is the reversal of `X_i`, and `D̄` (the reversal of `D`) is written `D.reverse`, as on the rendered page. "The unique string D ∈ D(τ, T, S) that is a prefix of …" is taken as hypotheses `D ∈ D(τ, T, S)` and `D` is a prefix of the suffix. `RangeBeg` is the published `rangeBeg` (Definition 3.1); prefix rank/select/queries are the published `prefixRank`, `prefixExtAccess`, `prefixExtMap`, `prefixContrMap`, `prefixSpecialPred` (Definition 3.30; `none`/`⊥` are `±∞`). `SA⁻¹` is `ISA`, `Φ` is `Phi` (Definition 3.18). The claim includes that the prefix special predecessor is a finite index `i′`; the identity `Φ_T[j] = s_{i′} − δ_text` is over `ℤ`. -/
theorem lemma_7_12 (T : List ℕ) (τ : ℕ) (hτ : τ ∈ Finset.Icc 1 (T.length / 2))
    (huniq : ∀ j ∈ Finset.Ico 1 T.length, T[j - 1]? ≠ T[T.length - 1]?) (S : Finset ℕ)
    (hS : IsSyncSet τ T S) :
    let nS := S.card
    let Astr := syncStrings τ T S
    ∀ j ∈ Finset.Icc 1 (T.length + 2 - 3 * τ) \ periodicPositions τ T,
      let s := succSet S j
      let δ := s - j
      ISA T j ≠ rangeBeg (factor T j (j + 3 * τ - 1)) T + 1 →
      ∀ i ∈ Finset.Icc 1 nS, sAt T S i = s →
        ∃ i' : ℕ, prefixSpecialPred Astr i (δ + 2 * τ) = (i' : WithBot ℕ) ∧
          (Phi T j : ℤ) = (sAt T S i' : ℤ) - δ := by sorry

end CentralStrQ.Supplement

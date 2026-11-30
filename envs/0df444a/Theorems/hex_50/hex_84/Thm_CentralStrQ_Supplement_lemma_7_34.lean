-- Prove2me | Theorems.hex_50.hex_84.Thm_CentralStrQ_Supplement_lemma_7_34
-- name    : CentralStrQ.Supplement.lemma_7_34
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:58:03.740641+00:00
-- url     : https://prove2.me/theorems/5084de37-eff3-4a2c-803d-060838af1810
-- title:
--   Lemma 7.34 — $\mathrm{LF}^{-1}$ at nonperiodic positions via prefix contraction mapping on $A_{\mathrm{str}}$
-- statement:
--   Let $T\in\Sigma^n$ be a text whose last symbol $T[n]$ does not occur in $T[1\,.\,.\,n)$, let $\tau\in[1\,.\,.\,\lfloor n/2\rfloor]$, and let $\mathsf S$ be a $\tau$-synchronizing set of $T$ (Definition 3.40). Denote $n_{\mathsf S}=|\mathsf S|$ and $(s_h)_{h\in[1\,.\,.\,n_{\mathsf S}]}=\mathrm{LexSorted}(\mathsf S,T)$ (the elements of $\mathsf S$ sorted by the lexicographic order of the suffixes starting there). Let $A_{\mathrm{str}}[1\,.\,.\,n_{\mathsf S}]$ be the sequence of strings
--   $$A_{\mathrm{str}}[h]=\overline{X_h},\qquad X_h=T^\infty[s_h-\tau\,.\,.\,s_h+2\tau),$$
--   where $\overline{Y}$ is the reversal of $Y$ and $T^\infty$ is the infinite power of $T$. Here $\mathsf R(\tau,T)$ is the set of $\tau$-periodic positions (Definition 3.38), and $\mathcal D(\tau,T,\mathsf S)=\{T[j\,.\,.\,\mathrm{succ}_{\mathsf S}(j)+2\tau) : j\in[1\,.\,.\,n-3\tau+2]\setminus\mathsf R(\tau,T)\}$ is the set of distinguishing prefixes (Definition 4.33).
--
--   Let $i\in[1\,.\,.\,n]$ and $p=\mathrm{SA}_T[i]$, and assume $p+1\in[1\,.\,.\,n-3\tau+2]\setminus\mathsf R(\tau,T)$. Let $D\in\mathcal D(\tau,T,\mathsf S)$ be the (unique) string of $\mathcal D(\tau,T,\mathsf S)$ that is a prefix of $T[p+1\,.\,.\,n]$, and let $a=T[p]$, $b=\mathrm{RangeBeg}(a\cdot D,T)$ and $r=i-b$. Then $1\le r\le \text{prefix-rank}_{A_{\mathrm{str}}}(n_{\mathsf S},\overline D\cdot a)$. Moreover, $r'=\text{prefix-contraction-mapping}_{A_{\mathrm{str}}}(r,\overline D\cdot a)$ is finite and
--   $$\mathrm{LF}^{-1}_T[i]=\mathrm{RangeBeg}(D,T)+r'.$$
--
--   **Formalization Note.** Strings are lists of natural numbers with 1-based positions. The overlines (reversals), lost in the text layer of the manuscript, are restored as on the rendered page. "The unique $D\in\mathcal D(\tau,T,\mathsf S)$ that is a prefix of …" is formalized by the two hypotheses $D\in\mathcal D(\tau,T,\mathsf S)$ and "$D$ is a prefix of …". The notions are the published platform definitions (`IsSyncSet`, `periodicPositions`, `sAt`, `distPrefixes`, `succSet`, `syncStrings`, `rangeBeg`, `SA`, `ISA`, `BWT`, `LF`, `LFinv`, `Phi`, prefix queries).
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 7.34, pp.124–125 (PDF pp.125–126)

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

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 7.34, pp.124–125 (PDF pp.125–126): "Let T ∈ Σⁿ, τ ∈ [1..⌊n/2⌋], and assume that T[n] does not occur in T[1..n). Let S be a τ-synchronizing set of T (Definition 3.40). Denote nS = |S| and (sh) = LexSorted(S, T) (Definition 3.14). Let Astr[1..nS] be defined by Astr[h] = X̄h, where Xh = T∞[sh − τ..sh + 2τ). Let i ∈ [1..n] and denote p = SAT[i]. Assume that p + 1 ∈ [1..n − 3τ + 2] \ R(τ, T) (Definition 3.38). Let D ∈ D(τ, T, S) (Definition 4.33) be the unique string in D(τ, T, S) that is a prefix of T[p + 1..n]. Denote a = T[p], b = RangeBeg(a·D, T), and r = i − b. Then, it holds 1 ≤ r ≤ prefix-rankAstr(nS, D̄·a). Moreover, letting r′ = prefix-contraction-mappingAstr(r, D̄·a), it holds LF⁻¹T[i] = RangeBeg(D, T) + r′."

**Formalization Note.** Strings are `List ℕ` with 1-based positions (`T[j]` is entry `j − 1`), `n = |T|`. "`T[n]` does not occur in `T[1..n)`" is `∀ j ∈ [1..n), T[j] ≠ T[n]`. `IsSyncSet τ T S` is the published τ-synchronizing set predicate (Definition 3.40), `R(τ, T)` is `periodicPositions τ T` (Definition 3.38), `LexSorted(S, T)` and `s_i` are `lexSorted`, `sAt` (Definition 3.14; `A_S[i] = s_i` is written `sAt T S i`). `D(τ, T, S)`, `succ_S` and `A_str[i] = rev(T^∞[s_i − τ..s_i + 2τ))` are the published `distPrefixes`, `succSet`, `syncStrings` (definition `CentralStrQ_Supp7_SyncStrings`). The text layer of the manuscript drops the overlines: `A_str[i]` is the reversal of `X_i`, and `D̄` (the reversal of `D`) is written `D.reverse`, as on the rendered page. "The unique string D ∈ D(τ, T, S) that is a prefix of …" is taken as hypotheses `D ∈ D(τ, T, S)` and `D` is a prefix of the suffix. `RangeBeg` is the published `rangeBeg` (Definition 3.1); prefix rank/select/queries are the published `prefixRank`, `prefixExtAccess`, `prefixExtMap`, `prefixContrMap`, `prefixSpecialPred` (Definition 3.30; `none`/`⊥` are `±∞`). `LF⁻¹` is `LFinv` (Definition 3.17); `a = T[p]` is `T.getD (p − 1) 0` (with `p ∈ [1..n]`), `a·D` is `a :: D`, `D̄·a` is `D.reverse ++ [a]`. The claim includes that the contraction query value is finite. -/
theorem lemma_7_34 (T : List ℕ) (τ : ℕ) (hτ : τ ∈ Finset.Icc 1 (T.length / 2))
    (huniq : ∀ j ∈ Finset.Ico 1 T.length, T[j - 1]? ≠ T[T.length - 1]?) (S : Finset ℕ)
    (hS : IsSyncSet τ T S) :
    let nS := S.card
    let Astr := syncStrings τ T S
    ∀ i ∈ Finset.Icc 1 T.length,
      let p := SA T i
      p + 1 ∈ Finset.Icc 1 (T.length + 2 - 3 * τ) \ periodicPositions τ T →
      ∀ D ∈ distPrefixes τ T S, D <+: suffix T (p + 1) →
        let a := T.getD (p - 1) 0
        let b := rangeBeg (a :: D) T
        let r := i - b
        (1 ≤ r ∧ r ≤ prefixRank Astr nS (D.reverse ++ [a])) ∧
          ∃ r' : ℕ, prefixContrMap Astr r (D.reverse ++ [a]) = some r' ∧
            LFinv T i = rangeBeg D T + r' := by sorry

end CentralStrQ.Supplement

-- Prove2me | Theorems.hex_c7.hex_4e.Thm_ProperEqExtensive_T57_lemma_4_1_algorithm
-- name    : ProperEqExtensive.T57.lemma_4_1_algorithm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:24:57.29771+00:00
-- url     : https://prove2.me/theorems/c74eaa07-31e0-5fd3-91aa-1acc92af37ca
-- title:
--   Lemma 4.1 (algorithmic part): a polynomial-time symbolic sequentially proper best response
-- statement:
--   There is a polynomial-time algorithm $A$ that, given (the code of) a tree-form decision problem $T$ with sequence set $\Sigma$ and a rational utility vector $u \in \mathbb Q^{\Sigma}$, outputs for each sequence $\sigma$ a polynomial $P_\sigma(\varepsilon) = \sum_e q_e \varepsilon^e$ with rational coefficients (exponents written in binary) such that, for some $\varepsilon_0 > 0$ and every $\varepsilon \in (0, \varepsilon_0]$, the vector $(P_\sigma(\varepsilon))_{\sigma}$ is an $\varepsilon$-sequentially proper best response to $u$:
--
--   $$
--   P(\varepsilon) \in X,\qquad P_\sigma(\varepsilon) > 0,\qquad u^*(\sigma) < u^*(\sigma') \implies P_\sigma(\varepsilon) \le \varepsilon P_{\sigma'}(\varepsilon).
--   $$
--
--   This is the algorithmic half of Lemma 4.1 (a pure symbolic proper best response is efficiently computable in extensive-form decision problems), in contrast with the NP-hardness for polytope games of Section 3.
-- source:
--   arXiv:2602.10096v1 (Brian Hu Zhang et al., The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 4.1, second sentence, p. 10 (PDF p. 12), proof on pp. 10-11

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.T57

open ProperEqExtensive

theorem lemma_4_1_algorithm :
    ∃ A : List Bool → List Bool, CookPvsNP.PolyTimeComputable A ∧
      ∀ (T : TFDP) (u : Fin T.m → ℚ), ∃ P : Fin T.m → List (ℚ × ℕ),
        A (T.enc ++ encRatVec u) = encList encPolyTerms (List.ofFn P) ∧
        T.IsSymbolicSeqProperBR (ratVec u) (fun σ => polyOfTerms (P σ)) := by sorry

end ProperEqExtensive.T57

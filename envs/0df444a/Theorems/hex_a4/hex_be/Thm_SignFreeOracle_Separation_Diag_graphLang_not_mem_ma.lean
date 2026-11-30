-- Prove2me | Theorems.hex_a4.hex_be.Thm_SignFreeOracle_Separation_Diag_graphLang_not_mem_ma
-- name    : SignFreeOracle.Separation.Diag.graphLang_not_mem_ma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:58:32.527512+00:00
-- url     : https://prove2.me/theorems/a4be5bba-508a-4a8e-9d49-a856540ec849
-- title:
--   Some joined oracle puts the graph language outside $\mathrm{MA}^O$
-- statement:
--   There exist graph blocks $(G_m,\pi_m)_m$ such that the promise problem $\mathtt{graphLang}(G_\bullet)$ does not belong to $\mathrm{MA}^O$ for the joined oracle $O=\mathtt{joinedOracle}(G_\bullet,\pi_\bullet)$.
--
--   This is the diagonalization in the proof of Theorem 1.1 of the source. Enumerate the MA verifiers $V_1,V_2,\dots$. At stage $i$ choose $n_i=4^{j_i}$ so large that Proposition 5.3 applies to the query algorithm obtained from $V_i$ (with all earlier blocks hard-wired), and so large that no earlier verifier on its stage input can query block $\mathrm{bits}(n_i)$. Proposition 5.3 provides a YES graph $G_{n_i}$ or a NO graph $F_{n_i}(U)$, with a labelling, on which $V_i$ errs on the input $0^{n_i}$; Lemma 3.9 and Proposition 3.12 place it in the YES or NO set of $\mathtt{graphLang}$.
-- source:
--   Hamoudi-Le Borgne-Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs (arXiv 2601), Sec. 5, proof of Theorem 1.1 (diagonalization using Proposition 5.3)

import Definitions.hex_03.hex_5e.Def_SignFreeOracle_Separation_Diag

set_option autoImplicit false

namespace SignFreeOracle.Separation.Diag

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

theorem graphLang_not_mem_ma : ∃ (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))),
    graphLang Gs ∉ MA (joinedOracle Gs πs) := by sorry

end SignFreeOracle.Separation.Diag

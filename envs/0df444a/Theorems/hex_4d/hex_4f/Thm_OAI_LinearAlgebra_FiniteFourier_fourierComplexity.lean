-- Prove2me | Theorems.hex_4d.hex_4f.Thm_OAI_LinearAlgebra_FiniteFourier_fourierComplexity
-- name    : OAI.LinearAlgebra.FiniteFourier.fourierComplexity
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-01T21:42:42.070103+00:00
-- url     : https://prove2.me/theorems/4d4fb2f9-5d24-521a-8bde-a414058b6e75
-- title:
--   Theorems 1.1 and 1.2, one transform — gate bounds for a Fourier transform and its inverse, and a lower bound with feedback
-- statement:
--   OpenAI, p. 1: “We prove that the optimal logarithmic exponent is $1/2$. A circuit needs at least order $\sqrt{\log N}$ gates per sample, and for every $\epsilon>0$ we construct circuits using $O_\epsilon((\log N)^{1/2+\epsilon})$ gates per sample. The bounds hold for every finite abelian group whose order is invertible in the field and whose characters take values there.”
--
--   OpenAI, p. 2: “The lower bound allows two further ways in which a circuit might save work. First, it may use feedback.”
--
--   The statement (`FourierComplexityTheorem` of the bundle `Def_FiniteFourierExponent`): there is a constant $c>0$ such that for every $\varepsilon>0$ there is $C>0$ such that, for every finite abelian group $G$ of order $N\ge2$ and every field $K$ in which $N$ is nonzero and which contains a primitive root of unity of order the exponent of $G$, writing $L=c\,N\sqrt{\log_2 N}$ and $U=C\,N(1+\log_2 N)^{1/2+\varepsilon}$:
--
--   1. $L\le C_K(F)\le U$, where $F$ is the Fourier matrix, with entries $\chi(g)$ over the characters $\chi:G\to K^\times$ and the elements $g$, and $C_K$ is the least number of binary linear gates of an acyclic circuit over $K$;
--   2. $L\le C_K(F^{-})\le U$, where $F^{-}$ is the normalized inverse transform, with entries $|G|^{-1}\chi(-g)$;
--   3. for every natural number $S$: if $F$ or $F^{-}$ lies in the Zariski closure over $\overline K$ of the matrices realized by regular feedback systems over $\overline K$ with at most $S$ states, then $L\le S$.
--
--   *Formalization note.* This is the case of a single transform ($J=1$) of the paper's Theorem 1.1, together with a lower bound for feedback systems without the low-rank and sparse error terms of Theorem 1.2. So there are no constants $\beta,\eta$: the closure is that of the feedback matrices alone. The batched statement with those error terms is the mission's goal, [`OAI.LinearAlgebra.FiniteFourier.batchedFourierComplexity`](https://prove2.me/theorems/76d86307-3030-54d0-9b74-3fd5abc543be). The phrase “logarithmic exponent” does not occur in the Lean statement, which asserts the two bounds. The groups lie in one type universe and the field in another.
-- source:
--   OpenAI, The logarithmic exponent of finite Fourier transforms, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf, pp. 1–2, Theorems 1.1 and 1.2, one transform; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean (result families 130 and 379), Apache License 2.0

import Definitions.hex_5e.hex_70.Def_FiniteFourierExponent

namespace OAI.LinearAlgebra.FiniteFourier

universe u v

theorem fourierComplexity : FourierComplexityTheorem.{u,v} := by
  sorry

end OAI.LinearAlgebra.FiniteFourier

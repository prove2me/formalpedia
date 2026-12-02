-- Prove2me | Theorems.hex_af.hex_cf.Thm_OAI_Hierarchy_Valiant_strict_inclusions
-- name    : OAI.Hierarchy.Valiant.strict_inclusions
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-01T22:05:56.17377+00:00
-- url     : https://prove2.me/theorems/afcf14f6-a5c0-5129-a03a-3284c0a33a24
-- title:
--   Theorem 1.1 — VF ⊊ VBP ⊊ VP ⊊ VNP over every field
-- statement:
--   OpenAI, p. 2: “**Theorem 1.1** (Three separations). Over every field $F$, $\mathsf{VF}_F \subsetneq \mathsf{VBP}_F \subsetneq \mathsf{VP}_F \subsetneq \mathsf{VNP}_F$.”
--
--   The statement: for every field $F$, the sets `VF F`, `VBP F`, `VP F` and `VNP F` of the bundle `Def_OAIValiantHierarchy` satisfy $\mathrm{VF}(F) \subsetneq \mathrm{VBP}(F)$, $\mathrm{VBP}(F) \subsetneq \mathrm{VP}(F)$ and $\mathrm{VP}(F) \subsetneq \mathrm{VNP}(F)$, all three together. Each is a strict inclusion of sets of polynomial families: every member of the smaller class belongs to the larger, and some member of the larger class does not belong to the smaller. A polynomial family consists of a finite variable set and a formal polynomial over $F$ for each index $n$; in all four classes the number of variables and the total degree are polynomially bounded in $n$. `VF` asks for formulas (trees of binary additions, subtractions and multiplications with variables and constants at the leaves) with polynomially many operations; `VBP` for algebraic branching programs with affine edge labels with polynomially many vertices and edges; `VP` for polynomially many binary gates with free reuse of intermediate values; `VNP` for sums, over all settings in $\{0,1\}$ of polynomially many witness variables, of a `VP` family. No uniformity of the formulas, programs or circuits in $n$ is asked. The statements of the two bundles give the definitions in full.
--
--   *Formalization note.* The statement is the first sentence of Theorem 1.1. The theorem goes on (p. 2): “With $n$ states per edge, the following graph families witness the three strict inclusions. The lower bounds hold in degree-component border complexity, with absolute constants for all sufficiently large $n$.” A table then lists the $n \times n$ square grid, the complete binary tree with $\lfloor \log_2(2n) \rfloor$ levels and the path on $n$ vertices, with their upper classes and the lower bounds $n^{\Omega((\log n)^{1/12})}$ for circuit size, $n^{\Omega(\sqrt{\log\log n})}$ for ABP size and $n^{\Omega(\log\log n)}$ for formula size, and the theorem adds a degree-component border formula size lower bound $n^{\Omega(\log\log n)}$ for the $n \times n$ determinant. None of the witness families, the quantitative bounds or border complexity appears in the statement. Where the paper allows an arbitrary affine form at each leaf of a formula free of charge (p. 4), the bundle's formulas have single variables and constants at their leaves and count every operation; the paper says that its “input conventions preserve the polynomial-size classes for families of polynomially bounded arity” (p. 4).
-- source:
--   OpenAI, Paths, trees and grids separate Valiant's hierarchy, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/paper.pdf, p. 2, Theorem 1.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ArithmeticHierarchy.lean (result family 379), Apache License 2.0

import Definitions.hex_8d.hex_28.Def_OAIValiantHierarchy

namespace OAI.Hierarchy.Valiant

theorem strict_inclusions (F : Type*) [Field F] :
    VF F ⊂ VBP F ∧ VBP F ⊂ VP F ∧ VP F ⊂ VNP F := by
  sorry

end OAI.Hierarchy.Valiant

-- Prove2me | Theorems.hex_5f.hex_38.Thm_TCS500_Atlas_TCS7409
-- name    : TCS500.Atlas.TCS7409
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:41.458848+00:00
-- url     : https://prove2.me/theorems/5f382ca8-1c03-50ff-ad29-6af45dd4d169
-- title:
--   Dense periodic behavior in surjective one-dimensional cellular automata (TCS-7409)
-- statement:
--   For every finite nonempty alphabet A, radius r≥0 and local rule $f:A^{2r+1}\to A$, let $F:A^{\mathbb Z}\to A^{\mathbb Z}$ be defined by $F(x)_i=f(x_{i-r},\ldots,x_{i+r})$. If F is surjective, must its temporally periodic configurations be dense in $A^{\mathbb Z}$?
--
--   A configuration is a two-sided infinite sequence of letters. Give A the discrete topology and A^Z the product topology: specifying finitely many coordinates gives a basic open cylinder. Surjectivity means every configuration y has a preimage x with F(x)=y. Temporal periodicity means F^p(x)=x for some positive integer p, which may depend on x. Density means that every finite word u over A occurs, at coordinates 0 through |u|−1, in some temporally periodic x. This cylinder condition is equivalent to topological density.
--
--   The target does not require x to be periodic under spatial translation. Joint spatial and temporal periodicity is a stronger stated property and must not replace the requested condition without a proved implication. Eventual temporal periodicity also differs from periodicity from time zero. The full shift includes every A-valued sequence; no forbidden-word subshift, special algebraic alphabet or reversibility promise is imposed.
--
--   Prove in Lean that every surjective local rule satisfies the cylinder condition, or give an explicit finite local rule, prove it is surjective, and exhibit a finite cylinder containing no temporally periodic configuration. Failure of spatial periodicity or of a particular period alone is insufficient.
-- source:
--   TCS-7409, Dense periodic behavior in surjective one-dimensional cellular automata, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7409. Mike Boyle; Bruce Kitchens Periodic Points for Onto Cellular Automata, Summary and introduction; dated author manuscript. https://www.math.umd.edu/~mboyle/papers/automata20oct98.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Automata.lean (AtlasA.TCS7409).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS7409 :
    AtlasA.TCS7409 := by sorry

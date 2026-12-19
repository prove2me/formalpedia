-- Prove2me | Theorems.hex_69.hex_df.Thm_ProperEqExtensive_CLSR_bvi_to_eol
-- name    : ProperEqExtensive.CLSR.bvi_to_eol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:03:50.297022+00:00
-- url     : https://prove2.me/theorems/69df0bbc-5768-5459-b8a5-340a0e4f7921
-- title:
--   Box-constrained affine variational inequalities are in PPAD
-- statement:
--   Box-constrained affine variational inequalities reduce to End-of-Line.
--
--   An instance of the BVI problem (definition `ProperEqExtensive_BVI`) is a rational matrix $M\in\mathbb Q^{m\times m}$, not necessarily symmetric, and a vector $c\in\mathbb Q^m$. A solution is an exact rational point $z\in[0,1]^m$ with
--
--   $$
--   z_i>0\Rightarrow (Mz+c)_i\le0,\qquad z_i<1\Rightarrow (Mz+c)_i\ge0\qquad(1\le i\le m).
--   $$
--
--   An instance of End-of-Line is a pair of Boolean circuits $S,P:\{0,1\}^n\to\{0,1\}^n$ with $P(0^n)=0^n\ne S(0^n)$. A solution is a string $x$ with $P(S(x))\ne x$, or with $S(P(x))\ne x$ and $x\neq0^n$.
--
--   The theorem states that there is a polynomial-time search reduction from the BVI problem to End-of-Line, so the BVI problem is in $\mathsf{PPAD}$.
--
--   The intended proof follows the route used on the platform for box-constrained quadratic programs. Approximate fixed points of the Lipschitz map $z\mapsto\Pi_{[0,1]^m}(z-(Mz+c))$ are found through a Sperner-type End-of-Line instance. They are then rounded to exact solutions by identifying the active constraints at a scale with a gap and solving the resulting linear system exactly (Etessami–Yannakakis rounding). Neither step uses symmetry of $M$.
--
--   **Formalization Note** The BVI problem is `ProperEqExtensive.BVI.bviSearch` and End-of-Line is `QuasiStrictNE.EndOfLine`.
-- source:
--   Etessami and Yannakakis 2010 (rounding of approximate solutions); Papadimitriou 1994 (Brouwer/Sperner in PPAD); platform theorems NetworkEquilibriumCLS.LinearNash.NetEOL.approxquad_to_eol and KKTRound.rounding_correct (same construction for symmetric M)

import Mathlib
import Definitions.hex_6c.hex_c1.Def_ProperEqExtensive_BVI
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine

namespace ProperEqExtensive.CLSR

theorem bvi_to_eol :
    CardinalMatching.SearchReduces ProperEqExtensive.BVI.bviSearch QuasiStrictNE.EndOfLine := by
  sorry

end ProperEqExtensive.CLSR

-- Prove2me | Theorems.hex_67.hex_72.Thm_PoincareFormalization_homotopyGroupMap_bijective_of_homology_isIso
-- name    : PoincareFormalization.homotopyGroupMap_bijective_of_homology_isIso
-- status  : Open
-- author  : @mathandai2026
-- created : 2026-12-09T13:44:21.149808+00:00
-- url     : https://prove2.me/theorems/67720844-f863-5fd8-a42c-6a96c7128a1a
-- title:
--   Hurewicz step of Hatcher's Corollary 4.33: a homology isomorphism of simply connected CW complexes induces isomorphisms on $\pi_n$, $n\ge 2$
-- statement:
--   Let $X$ and $Y$ be simply connected CW complexes, and let $f\colon X\to Y$ be a continuous map that induces isomorphisms on integral singular homology,
--   $f_*\colon H_k(X;\mathbb Z)\xrightarrow{\ \sim\ }H_k(Y;\mathbb Z)$ for all $k\ge 0$. Then for every $n\ge 2$ and every base point $x\in X$ the induced map
--
--   $$
--   f_*\colon \pi_n(X,x)\longrightarrow \pi_n\big(Y,f(x)\big)
--   $$
--
--   is bijective, hence an isomorphism of groups.
--
--   This is the homotopy-theoretic half of the homological Whitehead theorem (Hatcher, Corollary 4.33). In Hatcher's proof of that corollary it is the step that uses the relative Hurewicz theorem (Theorem 4.32). Combined with Whitehead's theorem (`Hatcher.whitehead`) it shows that $f$ is a homotopy equivalence (`PoincareFormalization.whitehead_homology_isIso`). In degrees $0$ and $1$ both groups are trivial, because $X$ and $Y$ are simply connected.
--
--   **Formalization Note**
--   - **Homology.** $H_k(-;\mathbb Z)$ and $f_*$ are `SP4Homology.H` and `SP4Homology.map`, i.e. Mathlib's singular homology with coefficients in $\mathbb Z$. "Isomorphism" means `IsIso` in `ModuleCat ℤ`.
--   - **CW complexes.** CW complexes are Hausdorff spaces with `Topology.CWComplex (Set.univ : Set X)`. They live in universe `Type`, as `SP4Homology` requires.
--   - **Homotopy groups.** The map on homotopy groups is `Hatcher.homotopyGroupMap` on `π_ n X x = HomotopyGroup (Fin n) X x`, and "isomorphism" means bijectivity.
--   - **Range of $n$.** The statement is restricted to $n\ge 2$, the range in which it has the content of the Hurewicz theorem.
-- source:
--   A. Hatcher, Algebraic Topology, Cambridge University Press, 2002 (author's edition: https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §4.2, Corollary 4.33 and its proof, pp. 367–368: for a map f: X → Y between simply-connected CW complexes inducing isomorphisms f_*: H_n(X) → H_n(Y) for each n, the proof (replacing Y by the mapping cylinder M_f, applying the relative Hurewicz theorem, Theorem 4.32, p. 366, and the long exact sequences of homology and homotopy groups) shows that f induces isomorphisms on all homotopy groups; here stated for π_n with n ≥ 2.

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.CWComplex.Classical.Basic
import Definitions.hex_f0.hex_6e.Def_SP4Homology
import Definitions.hex_10.hex_aa.Def_SP4HomologyMap
import Definitions.hex_a0.hex_0b.Def_Hatcher_HomotopyGroupMap

set_option autoImplicit false

open scoped Topology
open CategoryTheory

namespace PoincareFormalization

theorem homotopyGroupMap_bijective_of_homology_isIso
    (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y]
    [Topology.CWComplex (Set.univ : Set X)] [Topology.CWComplex (Set.univ : Set Y)]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) (hf : ∀ k : ℕ, IsIso (SP4Homology.map k f))
    (n : ℕ) (hn : 2 ≤ n) (x : X) :
    Function.Bijective (Hatcher.homotopyGroupMap f x : π_ n X x → π_ n Y (f x)) := by sorry

end PoincareFormalization

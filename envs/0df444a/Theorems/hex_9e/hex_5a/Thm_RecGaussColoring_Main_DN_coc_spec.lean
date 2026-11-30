-- Prove2me | Theorems.hex_9e.hex_5a.Thm_RecGaussColoring_Main_DN_coc_spec
-- name    : RecGaussColoring.Main.DN.coc_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:02:49.074985+00:00
-- url     : https://prove2.me/theorems/9e5ac2c7-986e-50da-90db-010290d3efe5
-- title:
--   cut-or-color: monochromatic certificate, sparse-cut properties, termination
-- statement:
--   Throughout, $\mathrm{alg}_P$ and its subroutines are the algorithm of the definition file `Def_RecGaussColoring_Main_DN_Alg` (KTY24, Algorithms 1–4, with Blum's subroutines and integer thresholds); $kk=\lfloor n^{a_{\mathrm{out}}/Q}\rfloor$ is the progress target and $\Psi=\lfloor n^{a_\Psi/Q}\rfloor$ Blum's parameter.
--
--   Let $r_0$ be a vertex, $S,T$ vertex sets and $t$ a vertex.
--   1. If $S\subseteq N(r_0)$ and cut-or-color$(S,T,t)$ reports "monochromatic", then in every proper 3-colouring in which $t$ and $r_0$ have different colours, $S$ is monochromatic.
--   2. If it reports the sparse cut $(X,Y)$, then $N_S(t)\subseteq X\subsetneq S$, $Y\subseteq T$, $N_T(X)\subseteq Y$, every $s\in S\setminus X$ has $|N_Y(s)|<\Psi$, and every $t'\in T\setminus Y$ has $|N_Y(N_{N(r_0)}(t'))|<\Psi$.
--   3. If $\Psi\ge1$ and $2n\le kk^2\Psi$, it does not fail.
--
--   These are the properties of KTY24's revised cut-or-color used in the inner-loop analysis (Lemmas 9, 11, 13).
-- source:
--   Kawarabayashi–Thorup–Yoneda, Better coloring of 3-colorable graphs, arXiv:2406.00357 (2024), Algorithm 2, invariant (vi), properties (ii)–(v) and Lemma 9 ("every colouring" form, as in Kawarabayashi–Thorup STACS 2014, Lemma 7)

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN

open RecGaussColoring.Main

theorem coc_spec (P : Prm) (I : Graph3) (r0 : Fin I.n) (S T : Finset (Fin I.n)) (t : Fin I.n) :
    (S ⊆ nb I r0 → cutOrColor I P r0 S T t = CCRes.mono →
      ∀ color : Fin I.n → Fin 3, (∀ i j, I.G.Adj i j → color i ≠ color j) → color t ≠ color r0 →
        ∀ x ∈ S, ∀ y ∈ S, color x = color y) ∧
    (∀ X Y, cutOrColor I P r0 S T t = CCRes.cut X Y →
      nbIn I S t ⊆ X ∧ X ⊆ S ∧ ¬ S ⊆ X ∧ Y ⊆ T ∧ nbSetIn I T X ⊆ Y ∧
      (∀ s ∈ S, s ∉ X → deg I Y s < P.psi I.n) ∧
      (∀ t' ∈ T, t' ∉ Y → (nbSetIn I Y (nbIn I (nb I r0) t')).card < P.psi I.n)) ∧
    (1 ≤ P.psi I.n → 2 * I.n ≤ P.kk I.n ^ 2 * P.psi I.n → cutOrColor I P r0 S T t ≠ CCRes.fail) := by sorry

end RecGaussColoring.Main.DN

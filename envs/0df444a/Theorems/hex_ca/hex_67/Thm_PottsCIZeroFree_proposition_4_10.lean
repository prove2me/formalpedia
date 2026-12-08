-- Prove2me | Theorems.hex_ca.hex_67.Thm_PottsCIZeroFree_proposition_4_10
-- name    : PottsCIZeroFree.proposition_4_10
-- status  : Proved
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T09:41:57.061945+00:00
-- url     : https://prove2.me/theorems/ca671bcc-b60c-5fb3-9166-cf198f43a2d7
-- title:
--   Proposition 4.10 (Conditional hard estimate): one-step coupling of hard list-flip chains on two root-local instances
-- statement:
--   Let $W$ be a finite set of $n=|W|$ free vertices and $q\ge1$. A **hard list instance** $F=(W,E,L)$ consists of a graph $E$ on $W$ and lists $L_u\subseteq[q]$; $\Omega_F$ is the set of proper colorings $X:W\to[q]$ with $X_u\in L_u$ for all $u$. The hard list-flip kernel $\Phi_F=\Phi^{\mathbf p}_F$ with **Vigoda's profile** $p_1=1,\ p_2=\tfrac{13}{42},\ p_3=\tfrac16,\ p_4=\tfrac2{21},\ p_5=\tfrac1{21},\ p_6=\tfrac1{84},\ p_s=0\ (s\ge7)$ proposes a uniform pair $(u,c)\in W\times[q]$ and, if $c\ne X_u$, swaps the colors $X_u$ and $c$ on the $\{X_u,c\}$-Kempe component $S_X(u,c)$ of $u$ with probability $p_{|S_X(u,c)|}/|S_X(u,c)|$ provided the result respects all lists (otherwise it stays).
--
--   Let $F_X=(W,E_X,L_X)$ and $F_Y=(W,E_Y,L_Y)$ be two hard list instances and $X,Y:W\to[q]$ two colorings that differ exactly at one vertex $v$, with $X_v=a\ne b=Y_v$, such that $X\in\Omega_{F_X}$, $Y\in\Omega_{F_Y}$, and (the conclusions of Lemma 4.8):
--   - $E_X$ and $E_Y$ have the same edges among vertices other than $v$, and $L_X(u)=L_Y(u)$ for $u\ne v$;
--   - for every $u$ with $X_u\notin\{a,b\}$, $vu\in E_X\iff vu\in E_Y$;
--   - for every color $c\notin\{a,b\}$, $c\in L_X(v)\iff c\in L_Y(v)$.
--
--   Put $N_c=\{u: X_u=Y_u=c,\ vu\in E_X\cup E_Y\}$ and $\ell=|L_X(v)\cap L_Y(v)|$. Then there is a coupling $(X',Y')$ of one step, $X'\sim\Phi_{F_X}(X,\cdot)$ and $Y'\sim\Phi_{F_Y}(Y,\cdot)$, such that
--   $$nq\,\mathbb E\bigl[\mathrm{Ham}(X',Y')-1\bigr]\ \le\ \frac{11}{6}\sum_{c\in[q]}|N_c|\ -\ \ell .$$
--
--   This is Proposition 4.10 (the conditional hard estimate, eq. (26)) of Shao–Shi. In the paper $F_X,F_Y$ are the hard instances produced by a common-coin activation of the soft Potts constraints at two adjacent colorings of a pinned graph $G\in\mathcal G_\Delta$; averaging (26) over the coins gives the soft path contraction, Lemma 4.11. The estimate extends Vigoda's one-step flip-dynamics analysis and its list-coloring version (Chen–Delcourt–Moitra–Perarnau–Postle, Section 6 and Appendix E) to two chains running on two *different* hard instances that differ only at the root.
--
--   **Formalization Note.** Conditioning on the coin outcome is encoded by fixing the two resulting hard instances; they are arbitrary subject to exactly the facts used by the proof (feasibility of the current colorings and the root-locality of Lemma 4.8), which every coin outcome satisfies. The kernel is `flipKernel vigodaProfile`; the coupling is a `MarkovMixing.IsCoupling` of the two rows, and $\mathbb E$ is the sum against it. $N_c$ ranges over all $c\in[q]$; no degree bound is needed (the root degree enters only through $\sum_c|N_c|$).
-- source:
--   Shao, Shi, Coupling Independence Implies Zero-Freeness, arXiv:2610.12456 (PDF sha256 831a1633…), p.19 (PDF p.21), Proposition 4.10, eq. (26), with Lemma 4.8 for the root-local structure

import Mathlib
import Definitions.hex_7b.hex_7a.Def_mm_transport
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_5e.hex_59.Def_PottsCIZeroFree_CouplingIndependent
import Definitions.hex_1c.hex_a1.Def_PottsCIZeroFree_softKernel

open Classical

namespace PottsCIZeroFree

theorem proposition_4_10 (q : ℕ) {W : Type*} [Fintype W] (EX EY : SimpleGraph W)
    (LX LY : W → Set (Fin q)) (X Y : W → Fin q) (v : W) (a b : Fin q) (hXv : X v = a)
    (hYv : Y v = b) (hab : a ≠ b) (hagree : ∀ u, u ≠ v → X u = Y u)
    (hX : IsFeasible EX LX X) (hY : IsFeasible EY LY Y)
    (hEoff : ∀ u w, u ≠ v → w ≠ v → (EX.Adj u w ↔ EY.Adj u w))
    (hLoff : ∀ u, u ≠ v → LX u = LY u)
    (hEroot : ∀ u, X u ≠ a → X u ≠ b → (EX.Adj v u ↔ EY.Adj v u))
    (hLroot : ∀ c, c ≠ a → c ≠ b → (c ∈ LX v ↔ c ∈ LY v)) :
    ∃ π : (W → Fin q) × (W → Fin q) → ℝ,
      MarkovMixing.IsCoupling (flipKernel vigodaProfile EX LX X)
        (flipKernel vigodaProfile EY LY Y) π ∧
      (Fintype.card W : ℝ) * q * ∑ p, π p * (ham p.1 p.2 - 1) ≤
        11 / 6 * ∑ c : Fin q,
            (Set.ncard {u | X u = c ∧ Y u = c ∧ (EX.Adj v u ∨ EY.Adj v u)} : ℝ) -
          (Set.ncard (LX v ∩ LY v) : ℝ) := by sorry

end PottsCIZeroFree

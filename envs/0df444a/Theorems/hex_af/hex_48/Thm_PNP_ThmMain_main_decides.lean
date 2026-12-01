-- Prove2me | Theorems.hex_af.hex_48.Thm_PNP_ThmMain_main_decides
-- name    : PNP.ThmMain.main_decides
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-11-30T19:44:04.988308+00:00
-- url     : https://prove2.me/theorems/af4839dd-68d2-5406-81d3-fbc3fd6d1ed0
-- title:
--   P = NP under the MAX-XOROR Gap-Hardness Hypothesis on the gadget family F
-- statement:
--   Under the MAX-XOROR Gap-Hardness Hypothesis on $\mathcal{F}$, $\mathrm{P}=\mathrm{NP}$.
--
--   A MAX NAE-3SAT instance $\Phi$ is a list of clauses on three distinct variables, and a clause is satisfied when its three literals do not all take the same value. Replacing each clause $\mathrm{NAE}(x,y,z)$ by the four MAX-XOROR clauses $a\vee(x\oplus y)$, $b\vee(y\oplus z)$, $c\vee(z\oplus x)$, $\neg c\vee(a\oplus b)$ on fresh variables $a,b,c$ of arbitrary sign gives the instance $\Xi(\Phi)$; the family $\mathcal{F}$ consists of these instances, and each of them has three distinct variables in every clause. The optimum satisfies $\mathrm{OPT}(\Xi(\Phi))=3m+\mathrm{OPT}(\Phi)$, where $m$ is the number of clauses of $\Phi$.
--
--   Hastad's inapproximability theorem for the predicate $x_1\vee(x_2\oplus x_3)$ applies to this family. The predicate accepts 6 of the 8 triples, so a random assignment satisfies a clause with probability $3/4$, and the accepting set contains the four odd-parity triples, which carry a pairwise independent distribution. Hastad's Long Code verifier therefore shows that for every $\varepsilon>0$ it is NP-hard to distinguish MAX-XOROR instances with $\mathrm{OPT}\ge(1-\varepsilon)|\Xi|$ from those with $\mathrm{OPT}\le(3/4+\varepsilon)|\Xi|$. The theorem needs two structural preconditions on the instances, and every $\Xi\in\mathcal{F}$ satisfies both: every clause acts on three distinct variables, because the three source variables of a clause of $\Phi$ and the three fresh variables $a,b,c$ are six distinct variables, and every literal may have either sign, because the signs of the source and fresh literals are arbitrary. Moreover $\mathrm{OPT}(\Xi(\Phi))=3m+\mathrm{OPT}(\Phi)\ge 3m=\tfrac34|\Xi(\Phi)|$, so every soundness parameter on $\mathcal{F}$ is at least $3/4$. A gap reduction into $\mathcal{F}$ with completeness $y$ and soundness $n\le\tfrac34 y$, in particular Hastad's parameters $y=1-\varepsilon$ and $n=\tfrac34+\varepsilon$ for every $0<\varepsilon<\tfrac{0.227}{1.977}\approx0.1148$, satisfies $n<0.977\,y$, and so meets the hypothesis below.
--
--   The Brakensiek--Huang--Potechin--Zwick algorithm returns for every MAX NAE-3SAT instance an assignment of value at least $\rho\,\mathrm{OPT}(\Phi)$ with $\rho\ge 0.908$. Extending this assignment to the gadget variables gives an assignment of $\Xi(\Phi)$ of value at least $0.977\,\mathrm{OPT}(\Xi(\Phi))$.
--
--   The hypothesis supplies rational constants $0\le n<y\le 1$ with $n<0.977\,y$ and a polynomial-time many-one reduction from Boolean satisfiability to $\mathcal{F}$: satisfiable formulas go to instances with $\mathrm{OPT}(\Xi)\ge y\,|\Xi|$ and unsatisfiable formulas to instances with $\mathrm{OPT}(\Xi)\le n\,|\Xi|$. Hence the value $V$ of the assignment is at least $0.977\,y\,|\Xi|$ exactly when the formula is satisfiable, and testing $V\ge 0.977\,y\,|\Xi|$ decides satisfiability in polynomial time, so $\mathrm{P}=\mathrm{NP}$.
--
--   The formal statement is the decision step of this argument: for every input $f$ there is an assignment $\tau$ of $\Xi(\Phi_f)$ such that $f$ is satisfiable if and only if $\tau$ satisfies at least $0.977\,y\,|\Xi(\Phi_f)|$ clauses. Its hypotheses are the ratio guarantee of the algorithm (`NaeRatio`) and the gap reduction of the hypothesis (`GapReduction`).
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/512de45d67f010242e1c6b4a4c7f5bde850935d1/doc/paper.tex#L157

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
open PNP.Gadget PNP.Semantics
open PNP.Cited

theorem PNP.ThmMain.main_decides {Form : Type*} {Sat : Form → Prop} {y n : ℚ}
    (hgap : n < 977 / 1000 * y) (R : GapReduction Form Sat y n) {ρ : ℚ}
    (hρ : 908 / 1000 ≤ ρ) {A : ∀ m : ℕ, (Fin m → Clause ℕ) → (ℕ → Bool)}
    (hA : NaeRatio ρ A) (f : Form) :
    ∃ τ : Target ℕ (R.size f) → Bool,
      (Sat f ↔ (977 / 1000 : ℚ) * y * ((4 * R.size f : ℕ) : ℚ) ≤
        (xiVal (R.inst f) (R.signs f) τ : ℚ)) := by sorry

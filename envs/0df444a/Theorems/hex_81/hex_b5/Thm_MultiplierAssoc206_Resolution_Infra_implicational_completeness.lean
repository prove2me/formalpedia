-- Prove2me | Theorems.hex_81.hex_b5.Thm_MultiplierAssoc206_Resolution_Infra_implicational_completeness
-- name    : MultiplierAssoc206.Resolution.Infra.implicational_completeness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:02:40.786522+00:00
-- url     : https://prove2.me/theorems/81b53d11-a24e-5219-b8b6-02533d88a5a0
-- title:
--   Implicational completeness of resolution with a $4^N$ size bound
-- statement:
--   Let $\Phi$ be a CNF formula over $N$ variables and let $C$ be a clause that is not a tautology (it contains no pair of complementary literals). Suppose that every assignment satisfying $\Phi$ satisfies $C$, i.e. $\Phi\models C$. Then some subclause $C'\subseteq C$ has a resolution derivation from $\Phi$ (without weakening) of length at most
--
--   $$4^{N}.$$
--
--   In particular (taking $C=\bot$), every unsatisfiable CNF has a resolution refutation of length at most $4^N$.
--
--   This is the standard implicational completeness of resolution; the size bound holds because every clause of a derivation from $\Phi$ is a set of literals over the $N$ variables of $\Phi$, so a derivation without repeated clauses has at most $2^{2N}$ lines. It is used to derive constant-size local consequences (Lemma 5.7 of the source) and to guarantee that $\mathrm{size}_{\mathrm{Res}}$ is attained.
--
--   **Formalization Note** Clauses are finsets of literals $(x,b)$, derivations are lists of clauses each of which is an initial clause or a resolvent of two earlier ones; $N$ is `numVars Φ`.
-- source:
--   Liew, Associativity of Multiplication Is Hard for Resolution (STOC 2027 #206), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/206.pdf, p.4 (Resolution is sound and complete ... some subclause of C has a resolution derivation from Φ) and Lemma 5.7, p.9

import Mathlib
import Definitions.hex_4d.hex_a6.Def_MultiplierAssoc206_Resolution_CNF

namespace MultiplierAssoc206.Resolution.Infra

open MultiplierAssoc206.Resolution

/-- Implicational completeness of resolution with a size bound: if a CNF `Φ` implies a
non-tautological clause `C`, then some subclause `C' ⊆ C` has a resolution derivation from `Φ`
of length at most `4 ^ N`, where `N` is the number of variables of `Φ`. -/
theorem implicational_completeness {α : Type} (Φ : CNF α) (C : Clause α)
    (hC : ¬ IsTautology C) (himp : ∀ a : α → Bool, CNFSat a Φ → ClauseSat a C) :
    ∃ π : List (Clause α), IsDerivation Φ π ∧ (∃ C' ⊆ C, π.getLast? = some C') ∧
      π.length ≤ 4 ^ numVars Φ := by sorry

end MultiplierAssoc206.Resolution.Infra

-- Prove2me | Theorems.hex_87.hex_30.Thm_NLTMGauged_claim_2_theorem_19
-- name    : NLTMGauged.claim_2_theorem_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:34.839228+00:00
-- url     : https://prove2.me/theorems/87303656-cb23-5ca3-8106-2d8d59629ce0
-- title:
--   Claim 2 (proof of Theorem 19) — repairing illegal sites maps H_F ∩ Im Q_e into the legal sector Q^legal_{eΔ}
-- statement:
--   Let $S$ be a qutrit check list (nonidentity commuting Paulis generating a stabilizer group without nonidentity scalars) with each qutrit incident on at most $\Delta\ge1$ checks, $H_n$ the Hamiltonian of Eq. (134), $e\ge0$ an integer and $Q_e:=1_{[0,e]}(H_n)$. For every $F$ with $|F|\le e$, $R_F(\mathcal H_F\cap\mathrm{Im}\,Q_e)\subseteq Q^{\rm legal}_{e\Delta}$.
--
--   Differences from the source:
--   - generalization: the setting of Theorem 19 (k ≥ 1, B_n > (3e + ⌊u/2⌋)Δ) → any check list with incidence ≤ Δ, Δ ≥ 1 (no assumption on k or on the energy barrier); reason: the claim's proof uses only the incidence bound, Δ ≥ 1 and |F| ≤ e; the paper's setting is a special case
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Claim 2 (proof of Theorem 19), p. 31

import Mathlib
import Definitions.hex_f4.hex_b2.Def_NLTMGauged_SyndromeSectors
import Definitions.hex_33.hex_5d.Def_NLTMGauged_Repair

open Matrix

namespace NLTMGauged

/-- **Claim 2 (proof of Theorem 19)** (arXiv:2609.40220v1, p. 31). For a qutrit check list
(nonidentity commuting Paulis generating a stabilizer group) with every qutrit incident on at most
`Δ ≥ 1` checks, `H_n` of Eq. (134), an integer `e ≥ 0`, `Q_e := 1_{[0,e]}(H_n)`, and every set `F`
of sites with `|F| ≤ e`: `R_F(H_F ∩ Im Q_e) ⊆ Q^legal_{eΔ}`. -/
theorem claim_2_theorem_19 {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (S : κ → QtOp n)
    (Δ e : ℕ) (hS : IsCheckList S) (hΔ : 1 ≤ Δ) (hinc : CheckIncidenceLE S Δ)
    (F : Finset (Fin n)) (hF : F.card ≤ e) :
    (illegalSector F ⊓ matRange (specProj (embeddedHam S) (Set.Icc 0 e))).map
        (Matrix.toLin' (repairOp F)) ≤ legalLowSector S (e * Δ) := by sorry

end NLTMGauged

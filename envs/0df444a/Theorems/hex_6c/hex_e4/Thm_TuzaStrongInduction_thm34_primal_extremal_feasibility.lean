-- Prove2me | Theorems.hex_6c.hex_e4.Thm_TuzaStrongInduction_thm34_primal_extremal_feasibility
-- name    : TuzaStrongInduction.thm34_primal_extremal_feasibility
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T16:29:22.617882+00:00
-- url     : https://prove2.me/theorems/6ce4cdac-3fa3-5119-87ea-9a4a65440825
-- title:
--   Strict Positivity and Feasibility of the Primal Extremal Witness in $\mathbb{Z}[\sqrt{56641}]$
-- statement:
--   For the explicit primal extremal point $(a_p, b_p, m_p, d_{b,p}, h_{b,p}, m_{\mathrm{ruin},p}) \in \mathbb{Z}[\sqrt{56641}]^6$ of `thm33_exact_primal_extremal_tightness`, every nonzero coordinate and structural gap is strictly positive under the constructive order `ZSqrt.pos`:
--
--   $$a_p > 0,\; b_p > 0,\; m_p > 0,\; d_{b,p} > 0,\; h_{b,p} > 0,\; m_{\mathrm{ruin},p} > 0,\; m_p - b_p > 0,\; b_p - a_p > 0.$$
--
--   Together with `thm33_exact_primal_extremal_tightness`, this certifies that the extremal witness is a strictly feasible primal solution to the strong-induction linear program.
--
--   **Formalization Note** Constructive sign verification in `ZSqrt` via exact integer squares (`ARR-2026-44H4743DA58AGA2Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strong Induction on the Old-Edge Core and Multiplicity Privacy: Breaking the 81/29 Barrier for Tuza's Conjecture", AIRR.SCIENCE record ARR-2026-44H4743DA58AGA2Q (v1), https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/ — src/TuzaStrongInduction.lean#L1103-L1122

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction

theorem TuzaStrongInduction.thm34_primal_extremal_feasibility :
    let a_p     : ZSqrt := ⟨-18063, 81⟩
    let b_p     : ZSqrt := ⟨-54189, 243⟩
    let m_p     : ZSqrt := ⟨23895, -81⟩
    let db_p    : ZSqrt := ⟨-248364, 1044⟩
    let hb_p    : ZSqrt := ⟨727029, -3051⟩
    let mruin_p : ZSqrt := ⟨-496728, 2088⟩
    ZSqrt.pos a_p ∧ ZSqrt.pos b_p ∧ ZSqrt.pos m_p ∧
    ZSqrt.pos db_p ∧ ZSqrt.pos hb_p ∧ ZSqrt.pos mruin_p ∧
    ZSqrt.pos (ZSqrt.sub m_p b_p) ∧
    ZSqrt.pos (ZSqrt.sub b_p a_p) := by sorry

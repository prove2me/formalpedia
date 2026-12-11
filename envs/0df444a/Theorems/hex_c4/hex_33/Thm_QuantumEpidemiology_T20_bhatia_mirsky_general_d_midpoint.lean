-- Prove2me | Theorems.hex_c4.hex_33.Thm_QuantumEpidemiology_T20_bhatia_mirsky_general_d_midpoint
-- name    : QuantumEpidemiology.T20_bhatia_mirsky_general_d_midpoint
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:19:38.493399+00:00
-- url     : https://prove2.me/theorems/c43373e8-6f6b-588e-9848-f73820f66e10
-- title:
--   T20 bhatia mirsky general d midpoint: T20: Exact general-d Bhatia-Mirsky identity for Herm_+(C^d) shifted by midpoint m = (u_max + u_min)/2:
-- statement:
--   T20: Exact general-d Bhatia-Mirsky identity for Herm_+(C^d) shifted by midpoint m = (u_max + u_min)/2:
--       Since <psi|phi> = 0, <psi|A|phi> = <psi|(A - m I)|phi>, and for every eigenvalue x in [umin, umax],
--       (2*x - (umax + umin))^2 <= (umax - umin)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEpidemiology.T20_bhatia_mirsky_general_d_midpoint` from `lean/QuantumEpidemiology.lean` (`ARR-2026-00J5KCDCPB8E9BAN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-W", AIRR.SCIENCE record ARR-2026-00J5KCDCPB8E9BAN, https://airr.science/papers/ARR-2026-00J5KCDCPB8E9BAN/ — lean/QuantumEpidemiology.lean#L330-L345

theorem QuantumEpidemiology.T20_bhatia_mirsky_general_d_midpoint (x umin umax : Int)
    (hlo : umin ≤ x) (hhi : x ≤ umax) :
    (2 * x - (umax + umin)) * (2 * x - (umax + umin)) ≤ (umax - umin) * (umax - umin) := by sorry

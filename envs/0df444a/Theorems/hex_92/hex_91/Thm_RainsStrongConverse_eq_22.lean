-- Prove2me | Theorems.hex_92.hex_91.Thm_RainsStrongConverse_eq_22
-- name    : RainsStrongConverse.eq_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:07.011996+00:00
-- url     : https://prove2.me/theorems/9291f8dd-0c98-58f5-929b-aca45dbbdb40
-- title:
--   Eq. (22) — the generalized Rains relative entropy is monotone under PPT-preserving and LOCC operations
-- statement:
--   Let $\mathbf D$ be a generalized divergence and $\rho_{AB}$ a state. For every PPT-preserving operation $\mathcal P_{AB\to A'B'}$ from $A{:}B$ to $A'{:}B'$,
--   $$R_{\mathbf D}(A{:}B)_\rho\ \ge\ R_{\mathbf D}(A'{:}B')_\omega,\qquad\omega_{A'B'}=\mathcal P_{AB\to A'B'}(\rho_{AB}),$$
--   and the same inequality holds for every LOCC operation $\mathcal P$ from $A{:}B$ to $A'{:}B'$.
--
--   Differences from the source:
--   - generalization: a generalized divergence D : S × P → ℝ → an EReal-valued family D over all finite systems, monotone under every CPTP map between finite systems; reason: the paper applies the notion to D̃α and D, which take +∞; every real-valued generalized divergence is an EReal-valued one, so the Lean statement specializes to the printed one
--   - reading: LOCC operations, defined only by citation of [37], [38] → finite-round LOCC: the closure of one-way rounds (finite instrument on one side, conditioned channel on the other) under composition; reason: the paper gives no definition; this is the standard finite-round class of [37], [38]
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Eq. (22) (Section III-A, p. 4), p. 4

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, Eq. (22) (Section III-A, p. 4): for every generalized divergence `D`, the
generalized Rains relative entropy is monotone under PPT-preserving operations from `A:B` to
`A′:B′`, `R_D(A′:B′)_{P(ρ)} ≤ R_D(A:B)_ρ`, and hence under LOCC operations. -/
theorem eq_22 (D : Divergence) (hD : IsGeneralizedDivergence D)
    {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (P : QMap (a × b) (a' × b')) (ρ : Matrix (a × b) (a × b) ℂ) (hρ : IsDensity ρ) :
    (IsPPTPreserving P → rainsRelEnt D (P ρ) ≤ rainsRelEnt D ρ) ∧
      (IsLOCC a b a' b' P → rainsRelEnt D (P ρ) ≤ rainsRelEnt D ρ) := by sorry

end RainsStrongConverse

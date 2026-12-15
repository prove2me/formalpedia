-- Prove2me | Theorems.hex_8b.hex_2e.Thm_MayersUSQC_formula_12
-- name    : MayersUSQC.formula_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:17.70438+00:00
-- url     : https://prove2.me/theorems/8b2ee7c4-b03c-51c4-9386-e9791f0e755a
-- title:
--   Formula (12) — $\operatorname{Tr}(E_v\Pi\rho\Pi')=\operatorname{Tr}(P_{c|q}E_{q|c}\Pi\rho\Pi')=p(c{:}q)\operatorname{Tr}_Q(E_{q|c}\Pi\rho_{c|q}\Pi')$
-- statement:
--   In the extended formalism, for any two operators $\Pi,\Pi'$ on $H^Q$ (acting as $I\otimes\Pi$, $I\otimes\Pi'$) and a view $v=(c,q)$ respecting C1 and C2:
--   $$\operatorname{Tr}(E_v\Pi\rho\Pi')=\operatorname{Tr}(P_{c|q}E_{q|c}\Pi\rho\Pi')$$
--   and, when $p(c{:}q)>0$, $\operatorname{Tr}(P_{c|q}E_{q|c}\Pi\rho\Pi')=p(c{:}q)\operatorname{Tr}_Q(E_{q|c}\Pi\rho_{c|q}\Pi')$.
--
--   Differences from the source:
--   - reading: the second equality, with ρ_{c|q} = p(c:q)^{−1} Σ … → the second equality for p(c:q) > 0; reason: ρ_{c|q} is undefined when p(c:q) = 0
--   - reading: the general model of Section 3.4: a classical tape ĉ, quantum registers H^Q, outcomes q̂ (Section 3.3 works with a finite orthonormal basis) → finite types Ĉ, Q̂ and a finite-dimensional H^Q = ℂ^{dQ}; reason: the paper's preliminaries (p. 362) define the partial trace through a finite basis
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Formula (12), p. 367

import Mathlib
import Definitions.hex_b4.hex_be.Def_MayersUSQC_GeneralModel

open scoped Kronecker

namespace MayersUSQC

/-- arXiv:quant-ph/9802025 (J. ACM 48(3) text), Formula (12) (p. 367): let `Π` and `Π′` be any two
operators on `H^Q` (acting as `I ⊗ Π`, `I ⊗ Π′` on `H^C ⊗ H^Q`) and `v = (c, q)` a view that
respects C1 and C2. Then
`Tr(E_v Π ρ Π′) = Tr(P_{c|q} E_{q|c} Π ρ Π′) = p(c:q) Tr_Q(E_{q|c} Π ρ_{c|q} Π′)`,
the second equality where `ρ_{c|q}` is defined (`p(c:q) > 0`). -/
theorem formula_12 {Ch Qh Q C dQ : Type*} [Fintype Ch] [Fintype Qh] [Fintype dQ]
    [DecidableEq dQ] [DecidableEq Q] [DecidableEq C] [DecidableEq Ch]
    (M : GeneralModel Ch Qh Q C dQ) (E' : C → Q → Matrix dQ dQ ℂ) (hC2 : M.IsC2 E')
    (c : C) (q : Q) (Pi1 Pi2 : Matrix dQ dQ ℂ) :
    Matrix.trace (M.povmExt c q * ((1 : Matrix Ch Ch ℂ) ⊗ₖ Pi1) * M.rhoExt *
        ((1 : Matrix Ch Ch ℂ) ⊗ₖ Pi2)) =
      Matrix.trace ((M.projCQ c q ⊗ₖ E' c q) * ((1 : Matrix Ch Ch ℂ) ⊗ₖ Pi1) * M.rhoExt *
        ((1 : Matrix Ch Ch ℂ) ⊗ₖ Pi2)) ∧
    (0 < M.pcq c q →
      Matrix.trace ((M.projCQ c q ⊗ₖ E' c q) * ((1 : Matrix Ch Ch ℂ) ⊗ₖ Pi1) * M.rhoExt *
          ((1 : Matrix Ch Ch ℂ) ⊗ₖ Pi2)) =
        (M.pcq c q : ℂ) * Matrix.trace (E' c q * Pi1 * M.rhoCQ c q * Pi2)) := by sorry

end MayersUSQC

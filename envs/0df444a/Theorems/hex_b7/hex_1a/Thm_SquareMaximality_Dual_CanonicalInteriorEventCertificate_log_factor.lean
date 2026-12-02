-- Prove2me | Theorems.hex_b7.hex_1a.Thm_SquareMaximality_Dual_CanonicalInteriorEventCertificate_log_factor
-- name    : SquareMaximality.Dual.CanonicalInteriorEventCertificate.log_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:33:57.527741+00:00
-- url     : https://prove2.me/theorems/b71a1fbc-1f7f-5196-a995-b13fe1dfb40d
-- title:
--   Canonical Interior Event Certificate: log factor
-- statement:
--   Logarithmic form used by `CanonicalFactorBounds`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/InteriorFactor.lean#L109-L116
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/InteriorFactor.lean#L109-L116

import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_b7.hex_1f.Def_SquareMaximality_Multigraph_Incompatible
import Definitions.hex_de.hex_ff.Def_SquareMaximality_Dual_InteriorFactor
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open SquareMaximality.Dual.CanonicalInteriorEventCertificate
variable {κ : ℝ} {A : Finset Point} {R S : ℕ}
variable {i : Fin (Boundary.canonicalInteriorCount R S A)}

theorem SquareMaximality.Dual.CanonicalInteriorEventCertificate.log_factor
    (d : CanonicalInteriorEventCertificate κ A R S i) :
    Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i) : ℝ) -
      Real.log (tauRect (R + 1) (S + 1) : ℝ) ≤
        -κ * (Boundary.canonicalInterior R S A i).card := by sorry

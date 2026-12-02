-- Prove2me | Theorems.hex_99.hex_bf.Thm_SquareMaximality_Dual_canonicalFactorBounds_of_interiorEvents
-- name    : SquareMaximality.Dual.canonicalFactorBounds_of_interiorEvents
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:33:57.711694+00:00
-- url     : https://prove2.me/theorems/99bffbdf-2d58-5e7c-8558-79e0d4e47c6c
-- title:
--   Dual: canonical Factor Bounds of interior Events
-- statement:
--   A boundary factor together with one explicit event certificate per
--   interior component constructs all per-component factor bounds.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/InteriorFactor.lean#L122-L132
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/InteriorFactor.lean#L122-L132

import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_b7.hex_1f.Def_SquareMaximality_Multigraph_Incompatible
import Definitions.hex_de.hex_ff.Def_SquareMaximality_Dual_InteriorFactor
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.canonicalFactorBounds_of_interiorEvents
    {κ : ℝ} {A : Finset Point} {R S : ℕ}
    (hboundary :
      Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
          Boundary.canonicalBoundary R S A) : ℝ) -
        Real.log (tauRect (R + 1) (S + 1) : ℝ) ≤
          -κ * (Boundary.canonicalBoundary R S A).card)
    (d : ∀ i, CanonicalInteriorEventCertificate κ A R S i) :
    CanonicalFactorBounds κ A R S := by sorry

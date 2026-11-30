-- Prove2me | Theorems.hex_b1.hex_24.Thm_FD1D_FiniteLaw_oddSymmetry_mul_of_invariant_neg_fixed
-- name    : FD1D.FiniteLaw.oddSymmetry_mul_of_invariant_neg_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:21.580049+00:00
-- url     : https://prove2.me/theorems/b12404ab-76de-4656-a30e-1af85e73be96
-- title:
--   Finite Law: odd Symmetry mul of invariant neg fixed
-- statement:
--   An invariant equivalence which negates one factor and fixes the other
--   makes their product an odd observable.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L51-L60
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L51-L60

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.FiniteLaw

theorem FD1D.FiniteLaw.oddSymmetry_mul_of_invariant_neg_fixed
    {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (e : Equiv.Perm Ω)
    (hμ : FiniteKernel.LawInvariant μ e) (f g : Ω → ℝ)
    (hf : ∀ ω, f (e ω) = -f ω) (hg : ∀ ω, g (e ω) = g ω) :
    μ.OddSymmetry (fun ω => f ω * g ω) := by sorry

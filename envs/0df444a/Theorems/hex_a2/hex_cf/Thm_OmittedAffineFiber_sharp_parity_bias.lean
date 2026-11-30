-- Prove2me | Theorems.hex_a2.hex_cf.Thm_OmittedAffineFiber_sharp_parity_bias
-- name    : OmittedAffineFiber.sharp_parity_bias
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:32:38.485384+00:00
-- url     : https://prove2.me/theorems/a2cf7322-aaec-5cb4-9224-13049d377305
-- title:
--   Exact minimax parity bias after deleting an affine subspace from a binary vector space
-- statement:
--   Let an affine subspace of codimension c≥1 in a finite binary vector space be deleted. Every probability mass distribution on its complement has some nonconstant parity with absolute bias at least 1/(2^c−1). The uniform distribution on the complement attains that minimum maximum. The fiber is specified by any surjective binary linear map and any right-hand side; no coordinate alignment or uniformity assumption is made on the competing distributions.
-- source:
--   Formalized research result, inventory entry P05-05.

import Definitions.hex_7f.hex_df.Def_B66P0505
open OmittedAffineFiber

theorem OmittedAffineFiber.sharp_parity_bias {X : Type} [AddCommGroup X] [Fintype X] [Module (ZMod 2) X] (c : Nat) (hc : 0<c) (f : X →ₗ[ZMod 2] (Fin c → ZMod 2)) (hf : Function.Surjective f) (a : Fin c → ZMod 2) : (∀ p : X → ℝ, OmittedAffineFiber.admissible f.toAddMonoidHom a p → ∃ χ : AddChar X ℂ, χ ≠ 0 ∧ 1/((2:ℝ)^c-1) ≤ ‖OmittedAffineFiber.bias p χ‖) ∧ OmittedAffineFiber.admissible f.toAddMonoidHom a (OmittedAffineFiber.uniform f.toAddMonoidHom a) ∧ ∀ χ : AddChar X ℂ, χ ≠ 0 → ‖OmittedAffineFiber.bias (OmittedAffineFiber.uniform f.toAddMonoidHom a) χ‖ ≤ 1/((2:ℝ)^c-1) := by sorry

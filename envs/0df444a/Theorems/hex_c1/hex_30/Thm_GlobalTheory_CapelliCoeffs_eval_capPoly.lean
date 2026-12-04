-- Prove2me | Theorems.hex_c1.hex_30.Thm_GlobalTheory_CapelliCoeffs_eval_capPoly
-- name    : GlobalTheory.CapelliCoeffs.eval_capPoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:46:59.407087+00:00
-- url     : https://prove2.me/theorems/c130e64e-ce5f-58c0-aba1-ba87f7fe8cc0
-- title:
--   Capelli Coeffs: eval cap Poly
-- statement:
--   The Capelli Coeffs construction uses the eval cap Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliCoeffDualWeylEqCoeffProd.lean#L63-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliCoeffDualWeylEqCoeffProd.lean#L63-L101

import Mathlib
import Definitions.hex_6b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalPol
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Definitions.hex_e1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliCoeffDualWeylEqCoeffProd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame Formalism.CohomologicalDescent.LD GlobalTheory.CapelliLink
noncomputable section
open GlobalTheory GlobalTheory.CapelliCoeffs
open Polynomial

theorem GlobalTheory.CapelliCoeffs.eval_capPoly (O : Type) [CommRing O] (N : ℕ) {M : Type} [AddCommGroup M] [Module O M]
    (Φ : FreeAlgebra O (Fin N × Fin N) →ₐ[O] Module.End O M) (v : ℤ) (L : ℕ)
    (hL : (capPoly O N).natDegree < L) :
    ∑ i ∈ Finset.range L, (v ^ i) • Φ ((capPoly O N).coeff i) =
      ((-1 : ℤ) ^ N) • Formalism.BranchingDeterminantCap.capDet (fun a b => Φ (FreeAlgebra.ι O (a, b))) (-v) := by sorry

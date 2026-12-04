-- Prove2me | Theorems.hex_9d.hex_0c.Thm_GlobalTheory_CapelliCoeffs_capDet_intertwine
-- name    : GlobalTheory.CapelliCoeffs.capDet_intertwine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:47:08.273479+00:00
-- url     : https://prove2.me/theorems/9d0c3571-f4ff-596e-825b-d512ffe8fa9b
-- title:
--   Capelli Coeffs: cap Det intertwine
-- statement:
--   The Capelli Coeffs construction uses the cap Det intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliCoeffDualWeylEqCoeffProd.lean#L29-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliCoeffDualWeylEqCoeffProd.lean#L29-L41

import Mathlib
import Definitions.hex_6b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalPol
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Definitions.hex_e1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliCoeffDualWeylEqCoeffProd
import Theorems.hex_6e.hex_35.Thm_GlobalTheory_BrCompare_capDet_intertwine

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

theorem GlobalTheory.CapelliCoeffs.capDet_intertwine {R S M M' : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module S M'] {n : ℕ} (ψ : M →+ M') (E : Fin n → Fin n → Module.End R M)
    (E' : Fin n → Fin n → Module.End S M') (h : ∀ i j x, ψ (E i j x) = E' i j (ψ x)) (u : ℤ) (x : M) :
    ψ (Formalism.BranchingDeterminantCap.capDet E u x) = Formalism.BranchingDeterminantCap.capDet E' u (ψ x) := by sorry

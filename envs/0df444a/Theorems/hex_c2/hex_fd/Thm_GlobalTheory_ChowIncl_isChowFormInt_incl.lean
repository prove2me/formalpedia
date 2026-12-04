-- Prove2me | Theorems.hex_c2.hex_fd.Thm_GlobalTheory_ChowIncl_isChowFormInt_incl
-- name    : GlobalTheory.ChowIncl.isChowFormInt_incl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:43:03.186709+00:00
-- url     : https://prove2.me/theorems/c2fd7911-bde9-5671-95c0-741504388f50
-- title:
--   Chow Incl: is Chow Form Int incl
-- statement:
--   The Chow Incl construction uses the is Chow Form Int incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormCoordinateSubstitution.lean#L95-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormCoordinateSubstitution.lean#L95-L106

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_49.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormCoordinateSubstitution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChowIncl
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt
variable {K : Type} [Field K] {N n : ℕ}

theorem GlobalTheory.ChowIncl.isChowFormInt_incl (K : Type) [Field K] (N n D δ : ℕ) (I : Ideal (MvPolynomial (Fin N) K))
    (I' : Ideal (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin (D + 1) × Fin N) K) (h : N ≤ n)
    (hI : ∀ q, q ∈ I' ↔ coordSubst
      (Matrix.of fun (j : Fin N) (k : Fin n) => if (j : ℕ) = (k : ℕ) then (1 : K) else 0) q ∈ I)
    (hf : IsChowFormInt I D δ f) :
    IsChowFormInt I' D δ
      (linSubst (Matrix.of fun (j : Fin N) (k : Fin n) => if (j : ℕ) = (k : ℕ) then (1 : K) else 0) f) := by sorry

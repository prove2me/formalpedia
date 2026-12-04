-- Prove2me | Theorems.hex_99.hex_bc.Thm_GlobalTheory_DefLift_BilFischer_pair_monomial
-- name    : GlobalTheory.DefLift.BilFischer.pair_monomial
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:34:31.277149+00:00
-- url     : https://prove2.me/theorems/99bcb3ee-3484-5e43-84f3-9403b0898eaf
-- title:
--   Bil Fischer: pair monomial
-- statement:
--   The Bil Fischer construction uses the pair monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBilinearFischerPairingMatrixEntryPolynomia.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBilinearFischerPairingMatrixEntryPolynomia.lean#L46-L50

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_60.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBilinearFischerPairingMatrixEntryPolynomia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.DefLift GlobalTheory.DefLift.BilFischer
variable {σ : Type} [Fintype σ]

theorem GlobalTheory.DefLift.BilFischer.pair_monomial (α : σ →₀ ℕ) (c : ℂ) (Q : MvPolynomial σ ℂ) :
    pair (monomial α c) Q = c * (wt α * coeff α Q) := by sorry

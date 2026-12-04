-- Prove2me | Theorems.hex_be.hex_3f.Thm_GlobalTheory_DefLift_BilFischer_wt_ne_zero
-- name    : GlobalTheory.DefLift.BilFischer.wt_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:21:57.880694+00:00
-- url     : https://prove2.me/theorems/be3fdd97-74ce-5c0c-b6fe-c41adc64be75
-- title:
--   Bil Fischer: wt ne zero
-- statement:
--   The Bil Fischer construction uses the wt ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBilinearFischerPairingMatrixEntryPolynomia.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBilinearFischerPairingMatrixEntryPolynomia.lean#L14-L15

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

theorem GlobalTheory.DefLift.BilFischer.wt_ne_zero (α : σ →₀ ℕ) : wt α ≠ 0 := by sorry

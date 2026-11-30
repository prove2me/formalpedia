-- Prove2me | Theorems.hex_b0.hex_09.Thm_GlobalTheory_MinorNorm_deriv_prod
-- name    : GlobalTheory.MinorNorm.deriv_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T22:28:32.147032+00:00
-- url     : https://prove2.me/theorems/b009ba68-6006-414c-888f-4bb39bfecd1d
-- title:
--   Minor Norm: deriv prod
-- statement:
--   The Minor Norm construction uses the deriv prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolarisationOperatorApplyVariable.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolarisationOperatorApplyVariable.lean#L14-L25

import Mathlib
import Definitions.hex_ae.hex_14.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BottomMinor
import Definitions.hex_1f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolarisationOperatorApplyVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.MinorNorm
variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem GlobalTheory.MinorNorm.deriv_prod {ι : Type} [DecidableEq ι] (D : Derivation ℂ R R) (s : Finset ι) (f : ι → R) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) • D (f i) := by sorry

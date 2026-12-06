-- Prove2me | Theorems.hex_cd.hex_a5.Thm_GlobalTheory_GoodMetric_PolyRep_lie_tensor
-- name    : GlobalTheory.GoodMetric.PolyRep.lie_tensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:45:06.061512+00:00
-- url     : https://prove2.me/theorems/cda51057-cb50-52cb-a2e0-7fd80b24c5cc
-- title:
--   Poly Rep: lie tensor
-- statement:
--   The Poly Rep construction uses the lie tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialMatrixFamilyRepLieTensorProduct.lean#L12-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialMatrixFamilyRepLieTensorProduct.lean#L12-L35

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMatrixFamilyRepLieTensorProduct
import Theorems.hex_44.hex_65.Thm_GlobalTheory_IsAmpleLB_tensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.PolyRep

theorem GlobalTheory.GoodMetric.PolyRep.lie_tensor {ι : Type} [Fintype ι] {m : ι → ℕ} (ρ σ : PolyRep m) {R : Type} [CommRing R]
    (A : Mat m R) :
    (ρ.tensor σ).lie A = kron (ρ.lie A) 1 + kron 1 (σ.lie A) := by sorry

-- Prove2me | Theorems.hex_ae.hex_5f.Thm_GlobalTheory_PolyTensor_phi_commute
-- name    : GlobalTheory.PolyTensor.phi_commute
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:16.322142+00:00
-- url     : https://prove2.me/theorems/ae5f0518-2a09-51bc-b863-e4d156425056
-- title:
--   Poly Tensor: phi commute
-- statement:
--   The Poly Tensor construction uses the phi commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolySubComm.lean#L68-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolySubComm.lean#L68-L78

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_eb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LKRes
open scoped TensorProduct
open GlobalTheory GlobalTheory.PolyTensor
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ)
  (γ : Matrix (Fin n) (Fin n) K)
variable (r : ℕ)

theorem GlobalTheory.PolyTensor.phi_commute (y : Matrix (Fin n) (Fin n) K) (hy : Commute y γ) (x : PolyAlg p K n γ ⊗[ℚ_[p]] Qr p r) :
    Commute (y.map (inclK p K r)) (phi p K n γ r x) := by sorry

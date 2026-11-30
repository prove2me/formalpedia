-- Prove2me | Theorems.hex_6d.hex_49.Thm_GlobalTheory_PolyTensor_phi_tw
-- name    : GlobalTheory.PolyTensor.phi_tw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:08.607444+00:00
-- url     : https://prove2.me/theorems/6d4972c8-f028-5378-bc83-fe48a59de3f3
-- title:
--   Poly Tensor: phi tw
-- statement:
--   The Poly Tensor construction uses the phi tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolySubComm.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolySubComm.lean#L53-L66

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

theorem GlobalTheory.PolyTensor.phi_tw (x : PolyAlg p K n γ ⊗[ℚ_[p]] Qr p r) :
    phi p K n γ r (tw p K n γ r x) = (phi p K n γ r x).map (sigKQ p K r) := by sorry

-- Prove2me | Theorems.hex_c7.hex_cc.Thm_GroundTheory_PAdicHodge_exists_not_mem_filTensor
-- name    : GroundTheory.PAdicHodge.exists_not_mem_filTensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:34:39.171715+00:00
-- url     : https://prove2.me/theorems/c7cc6437-bf19-5e24-8b5a-86038993503d
-- title:
--   PAdic Hodge: exists not mem fil Tensor
-- statement:
--   The PAdic Hodge construction uses the exists not mem fil Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRInvariants.lean#L286-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRInvariants.lean#L286-L293

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsLocalRing TensorProduct Module
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
local notation "Fil" => IsPerfectoidField.fil ℂ_[p] p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (V : Type*) [AddCommGroup V]
  [Module ℚ_[p] V]
variable {K V}
variable [FiniteDimensional ℚ_[p] V]

theorem GroundTheory.PAdicHodge.exists_not_mem_filTensor {x : 𝔹dR ⊗[ℚ_[p]] V} (hx : x ≠ 0) :
    ∃ i : ℤ, x ∉ filTensor K V i := by sorry

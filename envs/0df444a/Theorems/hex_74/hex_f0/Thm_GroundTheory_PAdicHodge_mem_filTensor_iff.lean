-- Prove2me | Theorems.hex_74.hex_f0.Thm_GroundTheory_PAdicHodge_mem_filTensor_iff
-- name    : GroundTheory.PAdicHodge.mem_filTensor_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:36:35.188127+00:00
-- url     : https://prove2.me/theorems/74f014e3-cfe4-568b-ad7c-be4f330808a8
-- title:
--   PAdic Hodge: mem fil Tensor iff
-- statement:
--   The PAdic Hodge construction uses the mem fil Tensor iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRInvariants.lean#L245-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRInvariants.lean#L245-L270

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

theorem GroundTheory.PAdicHodge.mem_filTensor_iff {ι : Type*} [Fintype ι] (v : Basis ι ℚ_[p] V) {i : ℤ}
    {x : 𝔹dR ⊗[ℚ_[p]] V} :
    x ∈ filTensor K V i ↔ ∀ j, (Algebra.TensorProduct.basis 𝔹dR v).repr x j ∈ Fil i := by sorry

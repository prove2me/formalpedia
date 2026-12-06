-- Prove2me | Theorems.hex_85.hex_81.Thm_GroundTheory_PAdicHodge_ACris_tensorBCrisPlusToBdRPlus_tmul
-- name    : GroundTheory.PAdicHodge.ACris.tensorBCrisPlusToBdRPlus_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:52:12.903504+00:00
-- url     : https://prove2.me/theorems/85815f2f-ec23-52e9-aee1-0d32608bb8f4
-- title:
--   ACris: tensor BCris Plus To Bd RPlus tmul
-- statement:
--   The ACris construction uses the tensor BCris Plus To Bd RPlus tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorK.lean#L132-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorK.lean#L132-L134

import Mathlib
import Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK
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
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
open GroundTheory.PAdicHodge.ACris
open scoped TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem GroundTheory.PAdicHodge.ACris.tensorBCrisPlusToBdRPlus_tmul (a : K) (b : BCrisPlus ℂ_[p] p) :
    tensorBCrisPlusToBdRPlus K (a ⊗ₜ b) = algClToBdR p a * iotaPlus ℂ_[p] p b := by sorry

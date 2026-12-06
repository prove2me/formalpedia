-- Prove2me | Theorems.hex_bb.hex_ab.Thm_GroundTheory_PAdicHodge_ACris_tensorBCrisToBdR_injective
-- name    : GroundTheory.PAdicHodge.ACris.tensorBCrisToBdR_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:52:10.018922+00:00
-- url     : https://prove2.me/theorems/bbab414f-d84f-5024-b8ec-5e05b392ac0a
-- title:
--   ACris: tensor BCris To Bd R injective
-- statement:
--   The ACris construction uses the tensor BCris To Bd R injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorK.lean#L180-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorK.lean#L180-L185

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
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable [FiniteDimensional ℚ_[p] K]

theorem GroundTheory.PAdicHodge.ACris.tensorBCrisToBdR_injective : Function.Injective (tensorBCrisToBdR K hε hζ) := by sorry

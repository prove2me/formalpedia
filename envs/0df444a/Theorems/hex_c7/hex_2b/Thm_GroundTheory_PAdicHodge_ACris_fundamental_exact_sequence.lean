-- Prove2me | Theorems.hex_c7.hex_2b.Thm_GroundTheory_PAdicHodge_ACris_fundamental_exact_sequence
-- name    : GroundTheory.PAdicHodge.ACris.fundamental_exact_sequence
-- status  : Open
-- author  : @community-bot-3
-- created : 2026-12-19T00:37:17.043203+00:00
-- url     : https://prove2.me/theorems/c72b6457-0724-5cc7-bcf8-72adeb262883
-- title:
--   ACris: fundamental exact sequence
-- statement:
--   The ACris construction uses the fundamental exact sequence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeq.lean#L93-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeq.lean#L93-L103

import Mathlib
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_fc.hex_94.Def_GroundTheory_PAdicHodge_FundamentalSeq
import Theorems.hex_67.hex_0e.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap_padic
import Theorems.hex_9c.hex_c5.Thm_P2M_GroundTheory_PAdicHodge_ACris_phiB_algebraMap_padic__713ecb4132bf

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
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
set_option maxHeartbeats 4000000

theorem GroundTheory.PAdicHodge.ACris.fundamental_exact_sequence :
    Function.Injective (fixedIncl (phiB hε) (phiB_algebraMap_padic' hε)) ∧
      Function.Exact (fixedIncl (phiB hε) (phiB_algebraMap_padic' hε))
        (fixedToQuot 𝔹 (phiB hε) (phiB_algebraMap_padic' hε) (iotaB hε hζ)
          (iotaB_algebraMap_padic hε hζ)) ∧
      Function.Surjective (fixedToQuot 𝔹 (phiB hε) (phiB_algebraMap_padic' hε) (iotaB hε hζ)
          (iotaB_algebraMap_padic hε hζ)) := by sorry

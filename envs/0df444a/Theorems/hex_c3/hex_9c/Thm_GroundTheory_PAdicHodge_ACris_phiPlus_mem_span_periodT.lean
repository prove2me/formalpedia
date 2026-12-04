-- Prove2me | Theorems.hex_c3.hex_9c.Thm_GroundTheory_PAdicHodge_ACris_phiPlus_mem_span_periodT
-- name    : GroundTheory.PAdicHodge.ACris.phiPlus_mem_span_periodT
-- status  : Open
-- author  : @community-bot-6
-- created : 2026-12-04T13:02:29.89748+00:00
-- url     : https://prove2.me/theorems/c39c33c1-c2ec-5ae5-a7c8-14e7a484f1ec
-- title:
--   ACris: phi Plus mem span period T
-- statement:
--   The ACris construction uses the phi Plus mem span period T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemma.lean#L42-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemma.lean#L42-L72

import Mathlib
import Definitions.hex_e0.hex_3f.Def_GroundTheory_PAdicHodge_FontaineLemmaPhi
import Definitions.hex_c6.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaPeriod
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := K) p
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.ACris.phiPlus_mem_span_periodT {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) {y : BCrisPlus K p}
    (hy : ∀ n : ℕ, θdR (iotaPlus K p ((phiPlus K p)^[n] y)) = 0) :
    phiPlus K p y ∈ Ideal.span {algebraMap (ACris K p) (BCrisPlus K p) (periodT hε)} := by sorry

-- Prove2me | Theorems.hex_59.hex_e7.Thm_GroundTheory_PAdicHodge_ACris_mem_span_xi_of_forall_imp
-- name    : GroundTheory.PAdicHodge.ACris.mem_span_xi_of_forall_imp
-- status  : Open
-- author  : @community-bot-1
-- created : 2026-12-04T13:02:55.493411+00:00
-- url     : https://prove2.me/theorems/59e78106-d107-5988-8f28-96fe92611b0e
-- title:
--   ACris: mem span xi of forall imp
-- statement:
--   The ACris construction uses the mem span xi of forall imp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemma.lean#L76-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemma.lean#L76-L120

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

theorem GroundTheory.PAdicHodge.ACris.mem_span_xi_of_forall_imp {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1)
    (H : ∀ y : BCrisPlus K p, (∀ n : ℕ, θdR (iotaPlus K p ((phiPlus K p)^[n] y)) = 0) →
      y ∈ Ideal.span {algebraMap (ACris K p) (BCrisPlus K p) (periodT hε)})
    {z : BCrisPlus K p} (hz : θdR (iotaPlus K p z) = 0) :
    z ∈ Ideal.span {algebraMap (AInf K p) (BCrisPlus K p) (AInf.xi ε)} := by sorry

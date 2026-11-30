-- Prove2me | Theorems.hex_b3.hex_5c.Thm_GroundTheory_PAdicHodge_AInf_natCast_ne_zero
-- name    : GroundTheory.PAdicHodge.AInf.natCast_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T10:52:50.877871+00:00
-- url     : https://prove2.me/theorems/b35c4041-74cf-4621-a059-624c43c0f6d2
-- title:
--   AInf: nat Cast ne zero
-- statement:
--   The AInf construction uses the nat Cast ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemmaAInf.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemmaAInf.lean#L35-L40

import Mathlib
import Definitions.hex_63.hex_d7.Def_GroundTheory_PAdicHodge_AInfXi
import Definitions.hex_0b.hex_79.Def_GroundTheory_PAdicHodge_AInfTopology
import Definitions.hex_b0.hex_9e.Def_GroundTheory_PAdicHodge_FontaineLemmaAInf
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
open GroundTheory.PAdicHodge.AInf
open _root_.WittVector
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)

theorem GroundTheory.PAdicHodge.AInf.natCast_ne_zero {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) : (p : 𝒪) ≠ 0 := by sorry

-- Prove2me | Theorems.hex_bc.hex_c5.Thm_GroundTheory_PAdicHodge_nonempty_absoluteGaloisGroup_tilt
-- name    : GroundTheory.PAdicHodge.nonempty_absoluteGaloisGroup_tilt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:41.201478+00:00
-- url     : https://prove2.me/theorems/bcc50d3b-2112-5ac0-932e-39ae782788d2
-- title:
--   PAdic Hodge: nonempty absolute Galois Group tilt
-- statement:
--   The PAdic Hodge construction uses the nonempty absolute Galois Group tilt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineWintenberger.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineWintenberger.lean#L108-L112

import Mathlib
import Definitions.hex_31.hex_5e.Def_GroundTheory_PAdicHodge_FWGalois
import Definitions.hex_5c.hex_fc.Def_GroundTheory_PAdicHodge_FWCharP
import Definitions.hex_72.hex_51.Def_GroundTheory_PAdicHodge_FontaineWintenberger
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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p]
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p

theorem GroundTheory.PAdicHodge.nonempty_absoluteGaloisGroup_tilt :
    Nonempty (Field.absoluteGaloisGroup K ≃ₜ* Field.absoluteGaloisGroup K♭) := by sorry

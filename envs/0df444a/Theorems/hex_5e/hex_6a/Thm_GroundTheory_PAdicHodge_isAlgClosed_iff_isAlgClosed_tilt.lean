-- Prove2me | Theorems.hex_5e.hex_6a.Thm_GroundTheory_PAdicHodge_isAlgClosed_iff_isAlgClosed_tilt
-- name    : GroundTheory.PAdicHodge.isAlgClosed_iff_isAlgClosed_tilt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:53.276207+00:00
-- url     : https://prove2.me/theorems/5e6a27c4-7415-5d5d-a09f-cea988c23aa1
-- title:
--   PAdic Hodge: is Alg Closed iff is Alg Closed tilt
-- statement:
--   The PAdic Hodge construction uses the is Alg Closed iff is Alg Closed tilt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineWintenberger.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineWintenberger.lean#L81-L88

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

theorem GroundTheory.PAdicHodge.isAlgClosed_iff_isAlgClosed_tilt : IsAlgClosed K ↔ IsAlgClosed K♭ := by sorry

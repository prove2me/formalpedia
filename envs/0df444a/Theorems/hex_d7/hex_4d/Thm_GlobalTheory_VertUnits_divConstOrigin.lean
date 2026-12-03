-- Prove2me | Theorems.hex_d7.hex_4d.Thm_GlobalTheory_VertUnits_divConstOrigin
-- name    : GlobalTheory.VertUnits.divConstOrigin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T07:00:06.657164+00:00
-- url     : https://prove2.me/theorems/d74d5160-7824-5610-8d45-91f71e7a0e51
-- title:
--   Vert Units: div Const Origin
-- statement:
--   The Vert Units construction uses the div Const Origin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivConstOrigin.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivConstOrigin.lean#L12-L24

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_3e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleStageDivisorStrictHenselisationOriginStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianModelOfDivisorOfConstantsStatement
import Definitions.hex_53.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstOriginNoethStatement
import Definitions.hex_d9.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstOrigin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.VertUnits

theorem GlobalTheory.VertUnits.divConstOrigin : GlobalTheory.VertUnits.DivConstOrigin := by sorry

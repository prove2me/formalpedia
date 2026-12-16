-- Prove2me | Theorems.hex_7b.hex_76.Thm_GlobalTheory_LatJet_jetCore_of
-- name    : GlobalTheory.LatJet.jetCore_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:43:22.638728+00:00
-- url     : https://prove2.me/theorems/7b765dc7-57f3-55e7-af72-5ade60373344
-- title:
--   Lat Jet: jet Core of
-- statement:
--   The Lat Jet construction uses the jet Core of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReprAlgebraMap.lean#L16-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReprAlgebraMap.lean#L16-L41

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_06.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal
open GlobalTheory GlobalTheory.LatJet

theorem GlobalTheory.LatJet.jetCore_of (h1 : JetRingEx) (h2 : JetLift) (h3 : JetBC) (h4 : JetAnalytic) : JetCore := by sorry

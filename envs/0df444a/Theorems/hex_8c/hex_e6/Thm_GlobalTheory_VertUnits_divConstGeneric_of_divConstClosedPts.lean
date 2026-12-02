-- Prove2me | Theorems.hex_8c.hex_e6.Thm_GlobalTheory_VertUnits_divConstGeneric_of_divConstClosedPts
-- name    : GlobalTheory.VertUnits.divConstGeneric_of_divConstClosedPts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:38:56.845299+00:00
-- url     : https://prove2.me/theorems/8ce6cc27-35a1-5e8b-a657-e04fa529a4ef
-- title:
--   Vert Units: div Const Generic of div Const Closed Pts
-- statement:
--   The Vert Units construction uses the div Const Generic of div Const Closed Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorsOfConstantsGenericFibreOfClosedPoints.lean#L287-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorsOfConstantsGenericFibreOfClosedPoints.lean#L287-L323

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_60.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalOverClosedPointClosedFibreStatement
import Definitions.hex_ab.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpecialisationToStrictlyHenselianStatement
import Definitions.hex_44.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictHenselisationEtaleOverPolynomialStatement
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFactorOfIndEtAtPrimeStatement
import Definitions.hex_3b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorsOfConstantsGenericFibreOfClosedPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
noncomputable section
open GlobalTheory GlobalTheory.VertUnits

theorem GlobalTheory.VertUnits.divConstGeneric_of_divConstClosedPts : DivConstClosedPts → DivConstGeneric := by sorry

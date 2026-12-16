-- Prove2me | Theorems.hex_51.hex_63.Thm_GlobalTheory_GoodLat_Obj_mLat
-- name    : GlobalTheory.GoodLat.Obj.mLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:56:50.53289+00:00
-- url     : https://prove2.me/theorems/5163142b-ef87-56d4-bef3-730b067bf0ab
-- title:
--   Obj: m Lat
-- statement:
--   The Obj construction uses the m Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCuspFormsFullLattice.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCuspFormsFullLattice.lean#L28-L29

import Mathlib
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulNonnegOfPow
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
import Definitions.hex_33.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCuspFormsFullLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Obj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT

theorem GlobalTheory.GoodLat.Obj.mLat : GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents.MLat := by sorry

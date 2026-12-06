-- Prove2me | Theorems.hex_84.hex_c9.Thm_GlobalTheory_CdvrPlaceVal_mem_range_iff_valV_le_one
-- name    : GlobalTheory.CdvrPlaceVal.mem_range_iff_valV_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:55:37.430878+00:00
-- url     : https://prove2.me/theorems/84c90567-0729-5709-bb56-e114a0b864c2
-- title:
--   Cdvr Place Val: mem range iff val V le one
-- statement:
--   The Cdvr Place Val construction uses the mem range iff val V le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRamificationCompleteDVRValuationEqMul.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRamificationCompleteDVRValuationEqMul.lean#L11-L24

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_8e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRamificationCompleteDVRValuationEqMul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
noncomputable section
open scoped WithZero
open GlobalTheory GlobalTheory.CdvrPlaceVal

theorem GlobalTheory.CdvrPlaceVal.mem_range_iff_valV_le_one (T : CDVR) (x : T.Fr) :
    x ∈ Set.range (algebraMap T.V T.Fr) ↔ valV T.V x ≤ 1 := by sorry

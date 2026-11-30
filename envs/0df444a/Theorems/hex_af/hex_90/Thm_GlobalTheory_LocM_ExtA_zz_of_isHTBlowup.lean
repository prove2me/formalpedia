-- Prove2me | Theorems.hex_af.hex_90.Thm_GlobalTheory_LocM_ExtA_zz_of_isHTBlowup
-- name    : GlobalTheory.LocM.ExtA.zz_of_isHTBlowup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:41:37.647302+00:00
-- url     : https://prove2.me/theorems/af90a5d3-131b-44ed-a159-b7c46f396592
-- title:
--   Ext A: zz of is HTBlowup
-- statement:
--   The Ext A construction uses the zz of is HTBlowup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L682-L686
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L682-L686

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
variable [Finite ι] [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (G : ∀ v, ModuliIntegralCharts.ExtA D (L v))

theorem GlobalTheory.LocM.ExtA.zz_of_isHTBlowup (HI : ∀ v, (G v).aHTI) {n : ℕ} (hn : 3 ≤ n) {Z' : (Loc.pi L).Mdl}
    (hZ : (Loc.pi L).IsHTBlowup Z' ((Loc.pi L).Xn n)) : (ExtA.pi G).ZZ n Z' := by sorry

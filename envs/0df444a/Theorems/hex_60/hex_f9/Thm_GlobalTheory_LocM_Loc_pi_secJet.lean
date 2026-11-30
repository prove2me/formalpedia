-- Prove2me | Theorems.hex_60.hex_f9.Thm_GlobalTheory_LocM_Loc_pi_secJet
-- name    : GlobalTheory.LocM.Loc.pi_secJet
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:36:40.911598+00:00
-- url     : https://prove2.me/theorems/60f9ed6a-96af-50cf-a89d-23803b0c4a99
-- title:
--   Loc: pi sec Jet
-- statement:
--   The Loc construction uses the pi sec Jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L486-L488
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L486-L488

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
variable (L : ι → ModuliIntegralCharts.Loc D r j p)

theorem GlobalTheory.LocM.Loc.pi_secJet (v : ι) (y : (L v).Pt (L v).Xm) (La : (Loc.pi L).Unim) (n DF : ℕ)
    (sg : (L v).At y (La v) n → (L v).Th y (La v) n) :
    (Loc.pi L).secJet ⟨v, y⟩ La n DF sg = (L v).secJet y (La v) n DF sg := by sorry

attribute [defeq] GlobalTheory.LocM.Loc.pi_secJet

-- Prove2me | Theorems.hex_86.hex_0a.Thm_GlobalTheory_LocM_Loc_pi_phiAt
-- name    : GlobalTheory.LocM.Loc.pi_phiAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:36:33.288484+00:00
-- url     : https://prove2.me/theorems/860a9883-3075-5045-8fad-7994c6804b89
-- title:
--   Loc: pi phi At
-- statement:
--   The Loc construction uses the pi phi At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L466-L467
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L466-L467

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

theorem GlobalTheory.LocM.Loc.pi_phiAt (φ : (Loc.pi L).PL) {Z : (Loc.pi L).Mdl} (v : ι) (y : (L v).Pt (Z v)) :
    (Loc.pi L).phiAt φ (Z := Z) ⟨v, y⟩ = (L v).phiAt (φ v) y := by sorry

attribute [defeq] GlobalTheory.LocM.Loc.pi_phiAt

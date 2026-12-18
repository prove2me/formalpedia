-- Prove2me | Theorems.hex_af.hex_00.Thm_GlobalTheory_Fc_RL_PrimAt_at_linked
-- name    : GlobalTheory.Fc.RL.PrimAt.at_linked
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:17:52.735476+00:00
-- url     : https://prove2.me/theorems/af00c3a3-37e0-56dc-b82d-3dd1d84eda83
-- title:
--   Prim At: at linked
-- statement:
--   The Prim At construction uses the at linked property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EntryHPAAtParameters.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EntryHPAAtParameters.lean#L23-L25

import Mathlib
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_e5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EntryHPAAtParameters
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.RL GlobalTheory.Fc.RL.PrimAt
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {p : Prm hL}

theorem GlobalTheory.Fc.RL.PrimAt.at_linked : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (N : NExt hL) (S : SExt) (Γ : GeoP),
    RL.At (prmR N S Γ) R1.PeriodAdmissibilityAtBundlePoints := by sorry

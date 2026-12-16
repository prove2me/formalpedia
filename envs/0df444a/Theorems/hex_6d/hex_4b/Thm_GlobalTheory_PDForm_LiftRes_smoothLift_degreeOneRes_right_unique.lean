-- Prove2me | Theorems.hex_6d.hex_4b.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_degreeOneRes_right_unique
-- name    : GlobalTheory.PDForm.LiftRes.smoothLift_degreeOneRes_right_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T11:56:22.293914+00:00
-- url     : https://prove2.me/theorems/6d4b6d5f-a156-5fd2-a0b9-130a04c9d4cf
-- title:
--   Lift Res: smooth Lift degree One Res right unique
-- statement:
--   The Lift Res construction uses the smooth Lift degree One Res right unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompatibleFormsCochainsEqDeRhamCochainsSmoothLif.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompatibleFormsCochainsEqDeRhamCochainsSmoothLif.lean#L145-L147

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_fc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBasStatement
import Definitions.hex_61.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLif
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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.LiftRes
variable {D : Data} (Λ : Lift D)

theorem GlobalTheory.PDForm.LiftRes.smoothLift_degreeOneRes_right_unique {k : (KL Λ).T1} {w w' : Tot1 (OAff D.s)} (h : Λ.Res1 k w) (h' : Λ.Res1 k w') : w = w' := by sorry

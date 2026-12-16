-- Prove2me | Theorems.hex_58.hex_6b.Thm_GlobalTheory_PDForm_LiftRes_part1
-- name    : GlobalTheory.PDForm.LiftRes.part1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T11:56:00.202549+00:00
-- url     : https://prove2.me/theorems/586b5b40-694b-55a3-a8eb-40fe8c479511
-- title:
--   Lift Res: part1
-- statement:
--   The Lift Res construction uses the part1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompatibleFormsCochainsEqDeRhamCochainsSmoothLif.lean#L200-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompatibleFormsCochainsEqDeRhamCochainsSmoothLif.lean#L200-L221

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_fc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBasStatement
import Definitions.hex_61.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLif
import Theorems.hex_31.hex_eb.Thm_Formalism_Q3_CMConjugation_part1
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_4e.hex_a4.Thm_PI_UnitaryGroupMassFormula_UnipVal_Main_part1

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

theorem GlobalTheory.PDForm.LiftRes.part1 : (∀ k, ∃! w, Λ.Res1 k w) ∧ (∀ w, ∃! k, Λ.Res1 k w) ∧ ∀ k w, Λ.Res1 k w →
    (k ∈ ((KK D.κ D.t).res Λ.L).Z1 ↔ w ∈ cechDeRhamTotalCocyclesOne (OAff D.s)) ∧
      ((∃ g, ((KK D.κ D.t).res Λ.L).D0 g = k) ↔ ∃ g, dTot0 (OAff D.s) g = w) := by sorry

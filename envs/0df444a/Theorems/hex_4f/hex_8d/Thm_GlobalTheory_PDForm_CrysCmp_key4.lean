-- Prove2me | Theorems.hex_4f.hex_8d.Thm_GlobalTheory_PDForm_CrysCmp_key4
-- name    : GlobalTheory.PDForm.CrysCmp.key4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:29:08.329094+00:00
-- url     : https://prove2.me/theorems/4f8dde00-7c1a-5211-be17-d418bbfa5f23
-- title:
--   Crys Cmp: key4
-- statement:
--   The Crys Cmp construction uses the key4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothLiftDegreeOneComparisonRelation.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothLiftDegreeOneComparisonRelation.lean#L59-L60

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_9a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCocycleFormEqConnectionFormStatement
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineForgetFormsBijectiveSiteAndPairsStatement
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLifStatement
import Definitions.hex_fc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBasStatement
import Definitions.hex_63.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothLiftDegreeOneComparisonRelation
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
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.CrysCmp

theorem GlobalTheory.PDForm.CrysCmp.key4 {G : Type} [AddCommGroup G] (A B C E : G) (h : A + B = C + E) : E - A = B - C := by sorry

-- Prove2me | Theorems.hex_c1.hex_05.Thm_GlobalTheory_ThetaDictCompare_isUnf_toU
-- name    : GlobalTheory.ThetaDictCompare.isUnf_toU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:15:45.324476+00:00
-- url     : https://prove2.me/theorems/c1051e56-a395-5eef-85b2-38a18ee877c5
-- title:
--   Theta Dict Compare: is Unf to U
-- statement:
--   The Theta Dict Compare construction uses the is Unf to U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ThetaDictionaryComparison.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ThetaDictionaryComparison.lean#L32-L33

import Mathlib
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_10.hex_78.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ArchimedeanCocycleCharacter
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_49.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueClassSumOfSeriesTotal
import Definitions.hex_27.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaDictionaryComparison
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
open GlobalTheory GlobalTheory.ThetaDictCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD NumberField
open Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AdelicNormWeight GlobalTheory.IndefiniteRowSideFullHecke.ArchimedeanCocycleCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {r : ℕ}

theorem GlobalTheory.ThetaDictCompare.isUnf_toU {σ : c.F →+* ℂ} (U : Formalism.L2.PjFree.Unf Xo c σ r) :
    Formalism.L2.Pj.IsUnf (toU U) ↔ Formalism.L2.PjFree.IsUnf U := by sorry

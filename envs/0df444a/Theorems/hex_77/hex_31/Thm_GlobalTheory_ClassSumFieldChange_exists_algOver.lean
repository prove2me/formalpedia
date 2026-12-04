-- Prove2me | Theorems.hex_77.hex_31.Thm_GlobalTheory_ClassSumFieldChange_exists_algOver
-- name    : GlobalTheory.ClassSumFieldChange.exists_algOver
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:27:28.946649+00:00
-- url     : https://prove2.me/theorems/773146d0-6085-54e8-81bf-4d13b3668359
-- title:
--   Class Sum Field Change: exists alg Over
-- statement:
--   The Class Sum Field Change construction uses the exists alg Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsThClsDDdBCIff.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsThClsDDdBCIff.lean#L23-L31

import Mathlib
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortValAtBc
import Definitions.hex_a3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RuleBaseChangeSectionValuesSemilinear
import Definitions.hex_e2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LevelCoverLargerCoeffFieldLyingOverStatement
import Definitions.hex_ae.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsThClsDDdBCIff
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
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FieldBC
open GlobalTheory GlobalTheory.ClassSumFieldChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F) {n : ℕ} (d : DeltaDat Xo c n)

theorem GlobalTheory.ClassSumFieldChange.exists_algOver (k : Type) [Field k] [IsAlgClosed k] [Algebra c.F k] :
    ∃ _ : Algebra c'.F k, AlgOver c c' hle k := by sorry

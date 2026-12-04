-- Prove2me | Theorems.hex_6e.hex_59.Thm_Formalism_MainNotions_BigCellDensity_weil_real
-- name    : Formalism.MainNotions.BigCellDensity.weil_real
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:04:57.999883+00:00
-- url     : https://prove2.me/theorems/6e59f38f-4f63-55d6-8bce-c9569583a3e1
-- title:
--   Big Cell Density: weil real
-- statement:
--   The Big Cell Density construction uses the weil real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BigCellDensity.lean#L251-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BigCellDensity.lean#L251-L295

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BigCellDensity
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] pairSp_borel
attribute [local instance] pairSpMt_borel

theorem Formalism.MainNotions.BigCellDensity.weil_real {k r : ℕ} (P : Measure (PairSp k r)) (μR : Measure (Mt k r)) [SFinite μR]
    (ν : Measure (PairSp k r)) (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (hq : ∀ f : PairSp k r → ENNReal, Measurable f →
      ∫⁻ x, f x ∂P = ∫⁻ x, (∫⁻ a, f (stabAct g (Matrix.of a) x) ∂μR) ∂ν)
    (u : PairSp k r → ℝ) (hu : Measurable u) (hi : Integrable u P) :
    (∀ᵐ x ∂ν, Integrable (fun a => u (stabAct g (Matrix.of a) x)) μR) ∧
      Integrable (fun x => ∫ a, u (stabAct g (Matrix.of a) x) ∂μR) ν ∧
      ∫ x, u x ∂P = ∫ x, (∫ a, u (stabAct g (Matrix.of a) x) ∂μR) ∂ν := by sorry

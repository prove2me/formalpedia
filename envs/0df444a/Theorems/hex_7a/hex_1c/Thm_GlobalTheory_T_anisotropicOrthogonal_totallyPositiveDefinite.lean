-- Prove2me | Theorems.hex_7a.hex_1c.Thm_GlobalTheory_T_anisotropicOrthogonal_totallyPositiveDefinite
-- name    : GlobalTheory.T.anisotropicOrthogonal_totallyPositiveDefinite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:24:03.32712+00:00
-- url     : https://prove2.me/theorems/7a1c7471-185b-5349-a5a4-5ffe88bdccd1
-- title:
--   T: anisotropic Orthogonal totally Positive Definite
-- statement:
--   The T construction uses the anisotropic Orthogonal totally Positive Definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnisotropicOrthogonalTotallyPositiveDefiniteStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnisotropicOrthogonalTotallyPositiveDefiniteStatement.lean#L11-L12

import Mathlib
import Definitions.hex_25.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicOrthogonalTotallyPositiveDefinite
import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_87.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicOrthogonalTotallyPositiveDefiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.anisotropicOrthogonal_totallyPositiveDefinite : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), GlobalTheory.Mass.PD (GlobalTheory.RowsOrb.hU X u) := by sorry

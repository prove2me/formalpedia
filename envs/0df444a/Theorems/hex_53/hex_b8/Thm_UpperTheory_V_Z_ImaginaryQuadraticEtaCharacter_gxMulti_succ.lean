-- Prove2me | Theorems.hex_53.hex_b8.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_gxMulti_succ
-- name    : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.gxMulti_succ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T05:59:52.702102+00:00
-- url     : https://prove2.me/theorems/53b86e8d-081f-52a3-b5ac-4a3be8ff77a5
-- title:
--   Imaginary Quadratic Eta Character: gx Multi succ
-- statement:
--   The Imaginary Quadratic Eta Character construction uses the gx Multi succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/LeviBlockInduction/GxMulti.lean#L68-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/LeviBlockInduction/GxMulti.lean#L68-L363

import Definitions.hex_d2.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_LeviBlockInduction_GxDefs
import Definitions.hex_03.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_LeviBlockInduction_GxMulti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Parabolic
open GroundTheory.Automorphic.GodementJacquet
open scoped NNReal ENNReal Classical ValuativeRel
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
set_option linter.unusedSectionVars false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [∀ n : ℕ, MeasurableSpace (GL (Fin n) F)] [∀ n : ℕ, BorelSpace (GL (Fin n) F)]
  {W : Type} [AddCommGroup W] [Module ℂ W]

theorem UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.gxMulti_succ (hB : GxBlock) {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {r : ℕ}
    (ih : GxMulti F W ψ r) : GxMulti F W ψ (r + 1) := by sorry

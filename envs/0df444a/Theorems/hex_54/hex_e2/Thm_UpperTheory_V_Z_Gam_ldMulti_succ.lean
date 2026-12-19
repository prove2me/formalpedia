-- Prove2me | Theorems.hex_54.hex_e2.Thm_UpperTheory_V_Z_Gam_ldMulti_succ
-- name    : UpperTheory.V.Z.Gam.ldMulti_succ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T05:59:14.03547+00:00
-- url     : https://prove2.me/theorems/54e22ddf-5ac1-5719-ab26-fea48b2b953a
-- title:
--   Gam: ld Multi succ
-- statement:
--   The Gam construction uses the ld Multi succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/GammaLaurentFactors/LaurentBlockInduction/LdMulti.lean#L95-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/GammaLaurentFactors/LaurentBlockInduction/LdMulti.lean#L95-L343

import Definitions.hex_bd.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LaurentBlockInduction_LdDefs
import Definitions.hex_0c.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LaurentBlockInduction_LdMulti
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
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Gam
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [∀ n : ℕ, MeasurableSpace (GL (Fin n) F)] [∀ n : ℕ, BorelSpace (GL (Fin n) F)]
  {W : Type} [AddCommGroup W] [Module ℂ W]

theorem UpperTheory.V.Z.Gam.ldMulti_succ (hB : LdBlock) {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {r : ℕ}
    (ih : LdMulti F W ψ r) : LdMulti F W ψ (r + 1) := by sorry

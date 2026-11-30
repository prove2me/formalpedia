-- Prove2me | Theorems.hex_78.hex_dc.Thm_GlobalTheory_cechTwoXZero_cechRestrictions
-- name    : GlobalTheory.cechTwoXZero_cechRestrictions
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:56:14.167953+00:00
-- url     : https://prove2.me/theorems/78dc1fc9-9865-46d1-8f5e-4b53544ba3c5
-- title:
--   Global Theory: cech Two XZero cech Restrictions
-- statement:
--   The Global Theory construction uses the cech Two XZero cech Restrictions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/ExistsPowMulPowEqOfIsZeroCechH.lean#L547-L551
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/ExistsPowMulPowEqOfIsZeroCechH.lean#L547-L551

import Mathlib
import Definitions.hex_66.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_HdimEqZeroOfSubsingleton
import Definitions.hex_6c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoCechComplexMapPresheafCubeRes
import Definitions.hex_aa.hex_95.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexExactAtOfIsLocalizedModuleRes
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe t v u
noncomputable section
open GlobalTheory
variable {X Y : Scheme.{u}} {ι : Type}
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] (F : X.Modules) (V : X.Opens)
  (U : Fin 2 → X.Opens)

theorem GlobalTheory.cechTwoXZero_cechRestrictions (x : sectionsOn F V) :
    cechTwoXZero R F V U (cechRestrictions R F V U x) =
      (sectionsOn.res R F inf_le_left x, sectionsOn.res R F inf_le_left x) := by sorry

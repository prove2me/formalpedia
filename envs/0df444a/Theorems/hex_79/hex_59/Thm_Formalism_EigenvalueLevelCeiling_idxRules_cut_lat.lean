-- Prove2me | Theorems.hex_79.hex_59.Thm_Formalism_EigenvalueLevelCeiling_idxRules_cut_lat
-- name    : Formalism.EigenvalueLevelCeiling.idxRules_cut_lat
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:32:16.105798+00:00
-- url     : https://prove2.me/theorems/795964a1-caa5-47a7-97f7-272bea9257dc
-- title:
--   Eigenvalue Level Ceiling: idx Rules cut lat
-- statement:
--   The Eigenvalue Level Ceiling construction uses the idx Rules cut lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MirabolicMackeyTheory/MirabolicMackeyProofs/IdxRules.lean#L199-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MirabolicMackeyTheory/MirabolicMackeyProofs/IdxRules.lean#L199-L215

import Mathlib
import Definitions.hex_2b.hex_64.Def_Formalism_MirabolicMackeyTheory_StatementL
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_a8.hex_2b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_IdxChange
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped nonZeroDivisors
noncomputable section
open Formalism Formalism.EigenvalueLevelCeiling
open Formalism.DivisionValues Formalism.HermitianLatticesTheory
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  {V' : Type*} [AddCommGroup V'] [Module K V'] [Module R V'] [IsScalarTower R K V']

theorem Formalism.EigenvalueLevelCeiling.idxRules_cut_lat {W W' : Submodule K V} (hW : W' ≤ W) {A : Submodule R V}
    (hA : A.FG ∧ Submodule.span K (A : Set V) = W) :
    (A ⊓ W'.restrictScalars R).FG ∧
      Submodule.span K ((A ⊓ W'.restrictScalars R : Submodule R V) : Set V) = W' := by sorry

-- Prove2me | Theorems.hex_b0.hex_42.Thm_GlobalTheory_FrobeniusFixedBasis_isScalarTower_sub
-- name    : GlobalTheory.FrobeniusFixedBasis.isScalarTower_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:53:08.418127+00:00
-- url     : https://prove2.me/theorems/b0426dc9-9055-56d1-a9f5-1bae53941c4f
-- title:
--   Frobenius Fixed Basis: is Scalar Tower sub
-- statement:
--   The Frobenius Fixed Basis construction uses the is Scalar Tower sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusFixedUnramifiedTowerBasis.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusFixedUnramifiedTowerBasis.lean#L15-L18

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_60.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusFixedUnramifiedTowerBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PMon.ResR TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.FrobeniusFixedBasis
variable {F K M : Type} [Field F] [Field K] [Algebra F K] [AddCommGroup M] [Module K M] [Module F M]
  [IsScalarTower F K M]

theorem GlobalTheory.FrobeniusFixedBasis.isScalarTower_sub (E : IntermediateField F K) : IsScalarTower F E M := by sorry

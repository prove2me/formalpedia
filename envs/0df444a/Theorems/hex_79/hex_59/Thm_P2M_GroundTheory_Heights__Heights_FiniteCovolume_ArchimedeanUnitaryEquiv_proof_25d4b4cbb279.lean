-- Prove2me | Theorems.hex_79.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchimedeanUnitaryEquiv_proof_25d4b4cbb279
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchimedeanUnitaryEquiv_proof_25d4b4cbb279
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T14:29:02.2426+00:00
-- url     : https://prove2.me/theorems/7959f5c6-9d21-5b1b-b52c-b9eab926e77c
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Archimedean Unitary Equiv proof 25d4b4cbb279: P2 M Ground Theory Heights  Heights Finite Covolume Archimedean Unitary Equiv proof 25d4b4cbb279
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Archimedean Unitary Equiv proof 25d4b4cbb279 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Archimedean Unitary Equiv proof 25d4b4cbb279 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PArchimedeanUnitaryEquiv.lean#L270-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PArchimedeanUnitaryEquiv.lean#L270-L272

import Mathlib
import Definitions.hex_81.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsAdelicSplit
import Definitions.hex_92.hex_7b.Def_GroundTheory_HeightsAndTheta_Theta_RealPlace
import Definitions.hex_a6.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchimedeanUnitaryEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField NumberField.InfinitePlace GroundTheory.Automorphic GroundTheory.Heights₂.Theta Module Matrix
  Topology TensorProduct NumberField.InfinitePlace.Completion
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] tensorTopology isModuleTopology_tensor isTopologicalRing_tensor
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [AddCommGroup W] [Module E W]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchimedeanUnitaryEquiv_proof_25d4b4cbb279 (h : HermitianForm F E W) (v : Basis ι E W) :
    ArchimedeanUnitaryEquiv.Statement h v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«ArchimedeanUnitaryEquiv».«proof» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchimedeanUnitaryEquiv_proof_25d4b4cbb279

-- Prove2me | Theorems.hex_51.hex_77.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_infiniteUnitaryEquiv_hermitianDiagonal_037a228d918b
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_infiniteUnitaryEquiv_hermitianDiagonal_037a228d918b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T14:29:14.87491+00:00
-- url     : https://prove2.me/theorems/5177c3b8-5976-53b1-993f-3e37a10444fd
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume infinite Unitary Equiv hermitian Diagonal 037a228d918b: P2 M Ground Theory Heights  Heights Finite Covolume infinite Unitary Equiv hermitian Diagona
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume infinite Unitary Equiv hermitian Diagonal 037a228d918b construction uses the P2 M Ground Theory Heights  Heights Finite Covolume infinite Unitary Equiv hermitian Diagonal 037a228d918b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PArchimedeanUnitaryEquiv.lean#L247-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PArchimedeanUnitaryEquiv.lean#L247-L264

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_infiniteUnitaryEquiv_hermitianDiagonal_037a228d918b (h : HermitianForm F E W) (v : Basis ι E W)
    (γ : h.unitaryGroup) :
    infiniteUnitaryEquiv h v (adeleSplit h v (hermitianDiagonal h v γ)).1 = archEmbed h v γ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«infiniteUnitaryEquiv_hermitianDiagonal» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_infiniteUnitaryEquiv_hermitianDiagonal_037a228d918b

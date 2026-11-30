-- Prove2me | Theorems.hex_6a.hex_21.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_adeleSplit_snd_hermitianDiagonal_5b6c90a2d714
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_adeleSplit_snd_hermitianDiagonal_5b6c90a2d714
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:30:01.867623+00:00
-- url     : https://prove2.me/theorems/6a219f7d-ce21-5b62-a4b5-fc61dfe9bbfc
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume adele Split snd hermitian Diagonal 5b6c90a2d714: P2 M Ground Theory Heights  Heights Finite Covolume adele Split snd hermitian Diagonal 5b6c90a2d714
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume adele Split snd hermitian Diagonal 5b6c90a2d714 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume adele Split snd hermitian Diagonal 5b6c90a2d714 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L101-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L101-L109

import Mathlib
import Definitions.hex_92.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsAdelicLattices
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
import Definitions.hex_16.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Automorphic
open scoped Pointwise
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (h : HermitianForm F E W) (v : Basis ι E W)
variable [IsTotallyReal F] [IsTotallyComplex E]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_adeleSplit_snd_hermitianDiagonal_5b6c90a2d714 (γ : h.unitaryGroup) :
    (adeleSplit h v (hermitianDiagonal h v γ)).2 =
      finDiag (gram h.toSesq v) ((unitaryPointsRationalEquivHermitian F E h v).symm γ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«adeleSplit_snd_hermitianDiagonal» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_adeleSplit_snd_hermitianDiagonal_5b6c90a2d714

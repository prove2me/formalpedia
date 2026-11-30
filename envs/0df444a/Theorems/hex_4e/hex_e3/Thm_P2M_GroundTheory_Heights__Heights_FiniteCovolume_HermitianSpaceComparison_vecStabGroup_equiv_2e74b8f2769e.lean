-- Prove2me | Theorems.hex_4e.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_vecStabGroup_equiv_2e74b8f2769e
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_vecStabGroup_equiv_2e74b8f2769e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:55:46.549039+00:00
-- url     : https://prove2.me/theorems/4ee32265-820b-5976-a21e-b488d86ed63f
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison vec Stab Group equiv 2e74b8f2769e: P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison vec Sta
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison vec Stab Group equiv 2e74b8f2769e construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison vec Stab Group equiv 2e74b8f2769e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/DivisionPairOfAdelicFormsFaceColumnsData.lean#L500-L524
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/DivisionPairOfAdelicFormsFaceColumnsData.lean#L500-L524

import Mathlib
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Definitions.hex_0c.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StDualIndexFinite
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type*} {E : Type} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable [IsCMField E]
variable {W : Type*} [AddCommGroup W] [Module E W] {N : ℕ}
variable (h : HermitianForm F E W) (v : Basis (Fin N) E W)
variable {h v}

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_vecStabGroup_equiv_2e74b8f2769e (L : Submodule (𝓞 E) (Fin N → E)) (x : W) :
    (vecStabGroup h v (latOf v L) x).map (realEquiv h v).toMonoidHom =
      IndefiniteRowSideFullHecke.FiniteCovolume.gammaVecInf (divisionPairOfAdelicFormsFaceColumnsData h v) L (v.equivFun x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«HermitianSpaceComparison».«vecStabGroup».«equiv» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_vecStabGroup_equiv_2e74b8f2769e

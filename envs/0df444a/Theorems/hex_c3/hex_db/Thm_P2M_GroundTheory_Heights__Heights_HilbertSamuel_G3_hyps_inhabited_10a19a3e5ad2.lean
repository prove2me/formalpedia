-- Prove2me | Theorems.hex_c3.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G3_hyps_inhabited_10a19a3e5ad2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_G3_hyps_inhabited_10a19a3e5ad2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:49:57.894309+00:00
-- url     : https://prove2.me/theorems/c3db671e-33af-5325-ba01-8b27fa5ecbe8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel G3 hyps inhabited 10a19a3e5ad2: P2 M Ground Theory Heights  Heights Hilbert Samuel G3 hyps inhabited 10a19a3e5ad2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel G3 hyps inhabited 10a19a3e5ad2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel G3 hyps inhabited 10a19a3e5ad2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsArith.lean#L795-L812
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsArith.lean#L795-L812

import Mathlib
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_ca.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsExamples
import Definitions.hex_db.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenHost
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_a3.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ProjDefs
import Definitions.hex_29.hex_02.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqZeroOfSecTraceMulEqZero
import Definitions.hex_62.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsNatMulMemConeRingIntFin
import Definitions.hex_32.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_HSClosing
import Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
import Definitions.hex_28.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenHSRes
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_00.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMDefs
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Theorems.hex_c0.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_Inter_DegreeGeneric_hyps_inhabited_36d80aab7c4b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
  Topology
noncomputable section
set_option linter.unusedSectionVars false
attribute [instance] HSMBlockDatum.meas HSMBlockDatum.borel
open ProjLine

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_G3_hyps_inhabited_10a19a3e5ad2 :
    IsArithVar (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) (1 + 1) ∧ Birational (ι := GlobalTheory (Fin 2)) y ∧
      IsNefBigDatum (ι := GlobalTheory (Fin 2)) ⊥ y 1 fsLine1 ∧ IsSmallGeneratedDatum (ι := GlobalTheory (Fin 2)) ⊥ y 1 fsLine1 ∧
      IsConjInvariantH fsLine1 ∧
      (∀ n, 1 ∣ n → Set.InjOn (AddMonoidHom.id FnField) (chartLat (ι := GlobalTheory (Fin 2)) y fsLine1.a n) ∧
        Set.MapsTo (AddMonoidHom.id FnField) (chartLat (ι := GlobalTheory (Fin 2)) y fsLine1.a n)
          (chartLat (ι := GlobalTheory (Fin 2)) y fsLine1.a n)) ∧
      ∀ η : ℝ, 0 < η → ∃ (n₀ : ℕ) (O : Set (Ix (Fin 2) → ℂ)), IsOpen O ∧
        mcPts (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) ⊆ closure (O ∩ mcPts (mCoordIdeal (ι := GlobalTheory (Fin 2)) y)) ∧
        ∀ n, n₀ ≤ n → 1 ∣ n → ∀ f ∈ chartLat (ι := GlobalTheory (Fin 2)) y fsLine1.a n,
          PtBoundOn (ι := GlobalTheory (Fin 2)) y fsLine1 fsLine1 n (O ∩ mcPts (mCoordIdeal (ι := GlobalTheory (Fin 2)) y))
            (Real.exp (n * η)) f (AddMonoidHom.id FnField f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«G3».«hyps_inhabited» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_G3_hyps_inhabited_10a19a3e5ad2

-- Prove2me | Theorems.hex_9d.hex_2c.Thm_GlobalTheory_HaarCoord_haar_coord_transfer
-- name    : GlobalTheory.HaarCoord.haar_coord_transfer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:36:30.0011+00:00
-- url     : https://prove2.me/theorems/9d2cc7e5-a4e0-59c1-b1c5-d33d0a461b0d
-- title:
--   Haar Coord: haar coord transfer
-- statement:
--   The Haar Coord construction uses the haar coord transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicHaarCoordinates.lean#L15-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicHaarCoordinates.lean#L15-L48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_0b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHaarCoordinates
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.HaarCoord

theorem GlobalTheory.HaarCoord.haar_coord_transfer : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ι : Type) [Fintype ι] (b : Module.Basis ι F E) (d : ℕ)
    (μ : @Measure (Fin d → AE F E) (borel _)), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ →
    ∃ ν : @Measure (Fin d × ι → AF F) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) ν ∧
      ∀ g : (Fin d × ι → AF F) → ℂ,
        (Integrable g ν → Integrable (fun u : Fin d → AE F E => g (fun p => (Algebra.TensorProduct.basis (AF F) b).repr (u p.1) p.2)) μ) ∧
        ∫ u, g (fun p => (Algebra.TensorProduct.basis (AF F) b).repr (u p.1) p.2) ∂μ = ∫ t, g t ∂ν := by sorry

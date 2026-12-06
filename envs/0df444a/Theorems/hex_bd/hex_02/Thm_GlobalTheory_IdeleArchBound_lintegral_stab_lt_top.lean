-- Prove2me | Theorems.hex_bd.hex_02.Thm_GlobalTheory_IdeleArchBound_lintegral_stab_lt_top
-- name    : GlobalTheory.IdeleArchBound.lintegral_stab_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:44:57.97381+00:00
-- url     : https://prove2.me/theorems/bd025684-1117-5703-ba54-fd30a4de73f7
-- title:
--   Idele Arch Bound: lintegral stab lt top
-- statement:
--   The Idele Arch Bound construction uses the lintegral stab lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleStabilizerDecayIntegralFinite.lean#L379-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleStabilizerDecayIntegralFinite.lean#L379-L425

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_cc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayMeasurable
import Definitions.hex_a4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerIsOpen
import Definitions.hex_d5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_MinkReal
import Definitions.hex_ef.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerDecayIntegralFinite
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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
open GlobalTheory.IdeleArchBound

theorem GlobalTheory.IdeleArchBound.lintegral_stab_lt_top :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (s : ℕ), 1 ≤ s →
    ∃ N : ℕ, ∀ μ : Measure (AE F E)ˣ, μ.IsHaarMeasure →
      ∫⁻ l in (GlobalTheory.IdeleTate.stab F E : Set (AE F E)ˣ),
        ENNReal.ofReal (((1 + GlobalTheory.IdeleDecay.size F E l.1) ^ N)⁻¹ * (GlobalTheory.IdeleTate.absInf F E l : ℝ) ^ s) ∂μ < ⊤ := by sorry

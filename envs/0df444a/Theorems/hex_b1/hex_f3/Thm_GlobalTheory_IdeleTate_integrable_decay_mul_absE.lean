-- Prove2me | Theorems.hex_b1.hex_f3.Thm_GlobalTheory_IdeleTate_integrable_decay_mul_absE
-- name    : GlobalTheory.IdeleTate.integrable_decay_mul_absE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:05:58.03275+00:00
-- url     : https://prove2.me/theorems/b1f3686f-9b60-522b-adff-f4326e023c0e
-- title:
--   Idele Tate: integrable decay mul abs E
-- statement:
--   The Idele Tate construction uses the integrable decay mul abs E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleDecayIntegrable.lean#L36-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleDecayIntegrable.lean#L36-L112

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_e6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayMeasurableStatement
import Definitions.hex_df.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerIsOpenStatement
import Definitions.hex_40.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerAbsFiniteEqOneStatement
import Definitions.hex_7e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecaySizeArchimedeanUnitInvariantStatement
import Definitions.hex_95.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummableStatement
import Definitions.hex_87.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerDecayIntegralFiniteStatement
import Definitions.hex_98.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayIntegrable
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay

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
open GlobalTheory GlobalTheory.IdeleTate
open GlobalTheory.IdeleDecay
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.modTop
attribute [local instance] GlobalTheory.IdeleTate.borelIdeleT

theorem GlobalTheory.IdeleTate.integrable_decay_mul_absE : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (s m : ℕ), 2 ≤ s → 0 < m →
    ∃ N : ℕ, ∀ μ : Measure (AE F E)ˣ, μ.IsHaarMeasure →
      Integrable (fun l => GlobalTheory.IdeleDecay.decay F E N m l * (absE F E l : ℝ) ^ s) μ := by sorry

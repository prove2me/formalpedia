-- Prove2me | Theorems.hex_90.hex_4b.Thm_GlobalTheory_T_idele_decay_integrable
-- name    : GlobalTheory.T.idele_decay_integrable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:09:15.542967+00:00
-- url     : https://prove2.me/theorems/904b7394-a799-5331-ae1a-6a01f0cf7e61
-- title:
--   T: idele decay integrable
-- statement:
--   The T construction uses the idele decay integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleDecayIntegrableStatement.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleDecayIntegrableStatement.lean#L13-L16

import Mathlib
import Definitions.hex_98.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayIntegrable
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_af.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayIntegrableStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.idele_decay_integrable : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (s m : ℕ), 2 ≤ s → 0 < m →
    ∃ N : ℕ, ∀ μ : Measure (AE F E)ˣ, μ.IsHaarMeasure →
      Integrable (fun l => GlobalTheory.IdeleDecay.decay F E N m l * (absE F E l : ℝ) ^ s) μ := by sorry

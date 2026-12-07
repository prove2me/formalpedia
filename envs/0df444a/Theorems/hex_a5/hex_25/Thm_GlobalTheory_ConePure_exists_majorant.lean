-- Prove2me | Theorems.hex_a5.hex_25.Thm_GlobalTheory_ConePure_exists_majorant
-- name    : GlobalTheory.ConePure.exists_majorant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:07:55.586493+00:00
-- url     : https://prove2.me/theorems/a5254da0-5bf0-519a-92b0-20cc743d0c38
-- title:
--   Cone Pure: exists majorant
-- statement:
--   The Cone Pure construction uses the exists majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerHaarUnfolding.lean#L56-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerHaarUnfolding.lean#L56-L73

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
import Definitions.hex_2b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteParts
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
import Definitions.hex_ec.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarEigenTripleStatement
import Definitions.hex_e0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerHaarEigenStatement
import Definitions.hex_90.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerHaarUnfolding
import Theorems.hex_71.hex_a8.Thm_GlobalTheory_Eis_exists_majorant
import Theorems.hex_c2.hex_c5.Thm_GlobalTheory_TruncKer_exists_majorant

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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConePure
attribute [-instance] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.measAF
open GroundTheory.Global GroundTheory.Global.IdeleGroup GlobalTheory.TateConv

theorem GlobalTheory.ConePure.exists_majorant (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (μ : Measure (AE F E)ˣ) [μ.IsHaarMeasure] {s : ℝ} (hs : 1 < s) {U : Set (Fin (Module.finrank F E) → Af F)}
    (hU : IsCompact U) : ∃ (N : ℕ) (m : (AE F E)ˣ → ℝ), Integrable m μ ∧ (∀ l, 0 ≤ m l) ∧ ∀ l : (AE F E)ˣ,
      (fun i => (GlobalTheory.XTermMaj.crd F E (l : AE F E) i).2) ∈ U →
      (1 + ∑ i, ∑ v : InfinitePlace F, ‖(GlobalTheory.XTermMaj.crd F E (l : AE F E) i).1 v‖) ^ (-(N : ℝ)) *
        (absE F E l : ℝ) ^ s ≤ m l := by sorry

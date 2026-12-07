-- Prove2me | Theorems.hex_4b.hex_ef.Thm_GlobalTheory_T_idele_abs_power_integrable
-- name    : GlobalTheory.T.idele_abs_power_integrable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:37:51.72564+00:00
-- url     : https://prove2.me/theorems/4bef5008-4db6-53cd-a1af-b4df6b6d00fe
-- title:
--   T: idele abs power integrable
-- statement:
--   The T construction uses the idele abs power integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleAbsPowerIntegrableStatement.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleAbsPowerIntegrableStatement.lean#L11-L15

import Mathlib
import Definitions.hex_a9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleAbsPowerIntegrable
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleAbsPowerIntegrableStatement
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

theorem GlobalTheory.T.idele_abs_power_integrable : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F)
    (μ : Measure (idelesAt E (evFin F v))), μ.IsHaarMeasure → ∀ C : Set (Fv F v ⊗[F] E), IsCompact C → ∀ e : ℕ, 1 ≤ e →
      IntegrableOn (fun l : idelesAt E (evFin F v) => (absE F E l.1 : ℝ) ^ e)
        {l | ((GlobalTheory.Doubling.unitFin F E v l.1 : (Fv F v ⊗[F] E)ˣ) : Fv F v ⊗[F] E) ∈ C} μ := by sorry

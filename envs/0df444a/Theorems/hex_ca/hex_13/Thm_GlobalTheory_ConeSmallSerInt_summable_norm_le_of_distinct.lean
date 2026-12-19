-- Prove2me | Theorems.hex_ca.hex_13.Thm_GlobalTheory_ConeSmallSerInt_summable_norm_le_of_distinct
-- name    : GlobalTheory.ConeSmallSerInt.summable_norm_le_of_distinct
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:53:48.992569+00:00
-- url     : https://prove2.me/theorems/ca13bf01-ee30-5974-be42-63fe49899c35
-- title:
--   Cone Small Ser Int: summable norm le of distinct
-- statement:
--   The Cone Small Ser Int construction uses the summable norm le of distinct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeSeriesRepresentativesSum.lean#L23-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeSeriesRepresentativesSum.lean#L23-L49

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_80.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerPeriodCaseBThird
import Definitions.hex_d8.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeSeriesRepresentativesSum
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
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallSerInt
open GlobalTheory.ConeSmallSer GlobalTheory.ConeSmallCT

theorem GlobalTheory.ConeSmallSerInt.summable_norm_le_of_distinct : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (x : Fin n → E) (T : Set (UA σ J)), GlobalTheory.ConeSmallCT.IsReps T x →
    ∀ f : UA σ J → ℂ, (∀ p ∈ ratU σ J, GlobalTheory.ConeSmallSer.StabLn x p → ∀ h, f (p * h) = f h) →
    ∀ (S : Type) (φ : S → UA σ J), (∀ s, φ s ∈ ratU σ J) → (∀ s s', GlobalTheory.ConeSmallSer.StabLn x (φ s * (φ s')⁻¹) → s = s') →
    ∀ (g : UA σ J) (C : ℝ), Summable (fun t : T => ‖f (t.1 * g)‖) → ∑' t : T, ‖f (t.1 * g)‖ ≤ C →
      Summable (fun s => ‖f (φ s * g)‖) ∧ ∑' s, ‖f (φ s * g)‖ ≤ C := by sorry

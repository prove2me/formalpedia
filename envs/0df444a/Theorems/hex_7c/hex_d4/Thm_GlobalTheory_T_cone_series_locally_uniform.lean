-- Prove2me | Theorems.hex_7c.hex_d4.Thm_GlobalTheory_T_cone_series_locally_uniform
-- name    : GlobalTheory.T.cone_series_locally_uniform
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:01:50.690482+00:00
-- url     : https://prove2.me/theorems/7cd4528c-ae5f-58f7-9564-be2154f93df3
-- title:
--   T: cone series locally uniform
-- statement:
--   The T construction uses the cone series locally uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeSeriesLocallyUniformStatement.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeSeriesLocallyUniformStatement.lean#L19-L24

import Mathlib
import Definitions.hex_98.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeSeriesLocallyUniform
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_8a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeSeriesLocallyUniformStatement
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
open GlobalTheory.ConeSmallMidJB
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cone_series_locally_uniform : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d d₁ : ℕ)
    (W : Spc F E d) (H' : Plane E d d₁) (R : ℝ≥0), (∀ u ∈ unip σ W H', ∃ γ ∈ ratU σ W.J ⊓ unip σ W H', ht (γ * u) ≤ R) →
    ∀ T : Set (UA σ W.J), GlobalTheory.ConeSmallCT.IsReps T H'.x → ∀ f : UA σ W.J → ℂ,
    (∀ p ∈ ratU σ W.J, GlobalTheory.ConeSmallSer.StabLn H'.x p → ∀ h, f (p * h) = f h) → GlobalTheory.ConeSmallCT.LocUnifSum f T →
    ∀ h, ∃ C : ℝ, ∀ u ∈ unip σ W H', Summable (fun t : T => ‖f (t.1 * (u * h))‖) ∧ ∑' t : T, ‖f (t.1 * (u * h))‖ ≤ C := by sorry

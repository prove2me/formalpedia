-- Prove2me | Theorems.hex_cc.hex_db.Thm_GlobalTheory_HermConstLift_constant_of_invariant
-- name    : GlobalTheory.HermConstLift.constant_of_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:32:43.679564+00:00
-- url     : https://prove2.me/theorems/ccdb8ec8-5e68-5782-be49-61ba76f22d11
-- title:
--   Herm Const Lift: constant of invariant
-- statement:
--   The Herm Const Lift construction uses the constant of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicInvariantSplitPlacesConst.lean#L32-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicInvariantSplitPlacesConst.lean#L32-L89

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_f5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSplitPlaceSkewHermitianUnitar
import Definitions.hex_c8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceSplitsCompletelyNotMemEmbedding
import Definitions.hex_63.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNormOneIdeles
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationDetOneStatement
import Definitions.hex_99.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDetNormOneBisStatement
import Definitions.hex_8d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SingleDotMulVecSingle
import Definitions.hex_a2.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneCharacterSplitPlaces
import Definitions.hex_95.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicInvariantSplitPlacesConst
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst
noncomputable section
open GlobalTheory GlobalTheory.HermConstLift

theorem GlobalTheory.HermConstLift.constant_of_invariant : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n : ℕ) (V : Spc F E n) (r s : ℕ), B.IsGood σ → V.IsHerm σ B r s → ∀ (T : Finset (Pl F)) (φ : UA σ V.J → ℂ), Continuous φ →
    (∀ γ ∈ ratU σ V.J, ∀ g, φ (γ * g) = φ g) →
    (∀ v : Pl F, v ∉ T → SplitsFully E v → ∀ g, ∀ k ∈ UAt σ V (evFin F v), φ (g * k) = φ g) → ∀ g g', φ g = φ g' := by sorry

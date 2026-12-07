-- Prove2me | Theorems.hex_7a.hex_2a.Thm_GlobalTheory_IsoPhaseNonzero_eq_zero_of_vecMul_gram
-- name    : GlobalTheory.IsoPhaseNonzero.eq_zero_of_vecMul_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:15:22.323649+00:00
-- url     : https://prove2.me/theorems/7a2a7daf-46b7-5996-b76b-be45f6f0dc68
-- title:
--   Iso Phase Nonzero: eq zero of vec Mul gram
-- statement:
--   The Iso Phase Nonzero construction uses the eq zero of vec Mul gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPhaseNontrivialCharacter.lean#L127-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPhaseNontrivialCharacter.lean#L127-L157

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_e7.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharExistsNeOne
import Definitions.hex_42.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseNontrivialCharacter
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
open GlobalTheory GlobalTheory.IsoPhaseNonzero
open GlobalTheory.UnipMass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.IsoPhaseNonzero.eq_zero_of_vecMul_gram {σ : E →ₐ[F] E} {B : Base F E} {n n₁ r s i₀ i₁ : ℕ} {X : Spc F E n}
    {X₁ : Spc F E n₁} {H : Plane E n n₁} (hσ : ∀ a, σ (σ a) = a) (hX : X.IsSkew σ B r s)
    (hH : H.IsAdapted σ B X X₁ i₀ i₁) (w : Fin n₁ → E) (hw : w ᵥ* X₁.J = 0) : w = 0 := by sorry

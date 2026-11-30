-- Prove2me | Theorems.hex_86.hex_71.Thm_GlobalTheory_SphJet_familyArrayLinearMap_matrixUnitFamilyActionGenerator
-- name    : GlobalTheory.SphJet.familyArrayLinearMap_matrixUnitFamilyActionGenerator
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:05:47.599729+00:00
-- url     : https://prove2.me/theorems/86715662-7d65-5010-b601-c03162fe0a9b
-- title:
--   Sph Jet: family Array Linear Map matrix Unit Family Action Generator
-- statement:
--   The Sph Jet construction uses the family Array Linear Map matrix Unit Family Action Generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerKTypesPTensorStableUnderK.lean#L198-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerKTypesPTensorStableUnderK.lean#L198-L222

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDim
import Definitions.hex_b8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerKTypesPTensorStableUnderK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SphJet
variable {n : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem GlobalTheory.SphJet.familyArrayLinearMap_matrixUnitFamilyActionGenerator (E : Fin n → Fin n → Module.End ℂ V) (j : W →ₗᵢ[ℂ] V) (a₀ : W →ₗ[ℂ] W)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : Yᴴ = -Y) (ha : ∀ v, j (a₀ v) = actM E ((-Y).map star) (j v))
    (G : PiLp 2 (fun _ : Fin n × Fin n => W)) :
    isometryArrayLinearMap n j (vmGen a₀ Y G) = ∑ c, ∑ d, (-star (Y c d)) • arrE E 1 c d (isometryArrayLinearMap n j G) := by sorry

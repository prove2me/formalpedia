-- Prove2me | Theorems.hex_be.hex_40.Thm_GlobalTheory_ConeProper_bound_scalar
-- name    : GlobalTheory.ConeProper.bound_scalar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:54:02.63373+00:00
-- url     : https://prove2.me/theorems/be409842-1113-5cf0-b911-f17787a37730
-- title:
--   Cone Proper: bound scalar
-- statement:
--   The Cone Proper construction uses the bound scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATwoTriplesIdentitySecond.lean#L177-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATwoTriplesIdentitySecond.lean#L177-L206

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_5b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairPeriodIdentityCaseATwo
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOpenCompactAtInfinity
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATwoTriplesIdentitySecond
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
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeProper
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord GlobalTheory.ConeCoords
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁}
variable {B : Base F E} {r' s' i₀ i₁ : ℕ} {H' : Plane E d d₁}

theorem GlobalTheory.ConeProper.bound_scalar (φ : AE F E →+* ℂ) (k : UA σ X.J) (l : (AE F E)ˣ) (x : Fin n → AE F E) (i₀ : Fin n)
    {N T δ : ℝ} (hN : 0 ≤ N) (hδ : 0 < δ) (hk : ∀ i j, ‖φ (mat k i j)‖ ≤ N) (hk' : ∀ i j, ‖φ (mat k⁻¹ i j)‖ ≤ N)
    (hx : ∀ j, ‖φ (x j)‖ ≤ T) (hx₀ : δ ≤ ‖φ (x i₀)‖)
    (hz : ∀ j, ‖φ ((mat k⁻¹ *ᵥ ((l : AE F E) • x) - x) j)‖ ≤ δ / 2) :
    ‖φ l.1‖ ≤ n * (N * (T + δ / 2)) / (δ / 2) ∧ ‖φ (l⁻¹).1‖ ≤ n * (N * (T + δ / 2)) / (δ / 2) := by sorry

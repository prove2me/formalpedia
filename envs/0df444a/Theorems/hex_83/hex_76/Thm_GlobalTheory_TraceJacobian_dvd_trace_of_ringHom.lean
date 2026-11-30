-- Prove2me | Theorems.hex_83.hex_76.Thm_GlobalTheory_TraceJacobian_dvd_trace_of_ringHom
-- name    : GlobalTheory.TraceJacobian.dvd_trace_of_ringHom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:12:46.895274+00:00
-- url     : https://prove2.me/theorems/8376d951-1f00-56cf-a748-d3cfe58433d8
-- title:
--   Trace Jacobian: dvd trace of ring Hom
-- statement:
--   The Trace Jacobian construction uses the dvd trace of ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantDvdTraceOfJacobianFiniteColength.lean#L171-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantDvdTraceOfJacobianFiniteColength.lean#L171-L205

import Mathlib
import Definitions.hex_cf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitDetOfProductMapNeZero
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTraceEqFormMulDiagonal
import Definitions.hex_57.hex_54.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantDvdTraceOfJacobianFiniteColength
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceJacobian

theorem GlobalTheory.TraceJacobian.dvd_trace_of_ringHom {A B σ : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [Fintype σ] [DecidableEq σ] (θ : MvPowerSeries σ A →+* B) (ι : A →+* B)
    (hι : ∀ c, θ (C c) = ι c) (hsurj : Function.Surjective θ)
    (f : σ → MvPowerSeries σ A) (hf0 : ∀ i, θ (f i) = 0)
    (ε : B →+* ResidueField A) (hε : ∀ s, ε (θ s) = residue A (constantCoeff s))
    (hW : ∀ a : Matrix σ σ B, (∀ i, ι (constantCoeff (f i)) = ∑ j, a i j * -θ (X j)) →
      a.det ∉ (maximalIdeal A).map ι)
    (δ : A) (U : B) (hJ : θ (Matrix.of fun i j => pderiv A j (f i)).det = ι δ * U)
    {r : ℕ} (b : Fin r → B) (hb : ∀ g, ∃! c : Fin r → A, g = ∑ i, ι (c i) * b i)
    (g : B) (M : Matrix (Fin r) (Fin r) A) (hM : ∀ j, g * b j = ∑ i, ι (M i j) * b i) :
    δ ∣ M.trace := by sorry

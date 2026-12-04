-- Prove2me | Theorems.hex_7f.hex_83.Thm_Formalism_L2_SG_Pf_WFL_quotRaw
-- name    : Formalism.L2.SG.Pf.WFL.quotRaw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:36:54.183533+00:00
-- url     : https://prove2.me/theorems/7f83fc10-0a38-51f9-8aa7-62f8d8718b46
-- title:
--   WFL: quot Raw
-- statement:
--   The WFL construction uses the quot Raw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/QuotRaw.lean#L128-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/QuotRaw.lean#L128-L175

import Mathlib
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.WFL.quotRaw (hQK : QuotProdK) (hHN : LocHNProps) (hNU : NUnimodLoc) {ι : Type} [Fintype ι]
    {ε : ι → Fin (2 * r + k + 1) → Bool} (e f : ι → Fin r → Fin (2 * r + k + 1) → ℂ)
    (z : ι → Fin (2 * r + k + 1) → ℂ) (wf : ι → Fin k → Fin (2 * r + k + 1) → ℂ) {T : ℝ} (hT : 0 < T)
    (hF : ∀ v, IsFrameJ (ε v) (e v) (f v) (wf v) (z0v T (z v)))
    (muN muH nuQ : Measure (∀ v, Formalism.REAL.UJ (ε v)))
    (hN : SigmaFinite muN ∧ muN ≠ 0 ∧ muN {s | ∀ v, InN (ε v) (e v) (z v) (uMat (s v))}ᶜ = 0 ∧
      ∀ s ∈ {s : ∀ v, Formalism.REAL.UJ (ε v) | ∀ v, InN (ε v) (e v) (z v) (uMat (s v))}, muN.map (fun x => s * x) = muN)
    (hH : SigmaFinite muH ∧ muH ≠ 0 ∧ muH {s : ∀ v, Formalism.REAL.UJ (ε v) | ∀ v, (∀ a, uMat (s v) *ᵥ e v a = e v a) ∧
        (∀ a, uMat (s v) *ᵥ f v a = f v a) ∧ uMat (s v) *ᵥ z v = z v}ᶜ = 0 ∧
      ∀ s ∈ {s : ∀ v, Formalism.REAL.UJ (ε v) | ∀ v, (∀ a, uMat (s v) *ᵥ e v a = e v a) ∧
        (∀ a, uMat (s v) *ᵥ f v a = f v a) ∧ uMat (s v) *ᵥ z v = z v}, muH.map (fun x => s * x) = muH)
    (hW : ∀ F : (∀ v, Formalism.REAL.UJ (ε v)) → ENNReal, Measurable F →
      ∫⁻ x, F x ∂(Measure.pi fun v => Formalism.REAL.muG (ε v)) =
        ∫⁻ x, (∫⁻ s, F (s * x) ∂((muN.prod muH).map (fun p => p.1 * p.2))) ∂nuQ) :
    ∃ (μS νl : ∀ v, Measure (Formalism.REAL.UJ (ε v))) (C : ENNReal), C ≠ 0 ∧ C ≠ ⊤ ∧
      (∀ v, IsLocHaar (HNset (ε v) (e v) (f v) (wf v) (z0v T (z v)) (zBv k r T)) (μS v) ∧ IsLocQuot (μS v) (νl v)) ∧
      ∀ F : ∀ v, Formalism.REAL.UJ (ε v) → ENNReal, (∀ v, Measurable (F v)) →
        (∀ v, ∀ s ∈ HNset (ε v) (e v) (f v) (wf v) (z0v T (z v)) (zBv k r T), ∀ x, F v (s * x) = F v x) →
        ∫⁻ x, ∏ v, F v (x v) ∂nuQ = C * ∏ v, ∫⁻ y, F v y ∂(νl v) := by sorry

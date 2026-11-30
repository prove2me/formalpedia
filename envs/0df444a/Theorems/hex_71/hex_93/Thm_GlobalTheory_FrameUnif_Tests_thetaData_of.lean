-- Prove2me | Theorems.hex_71.hex_93.Thm_GlobalTheory_FrameUnif_Tests_thetaData_of
-- name    : GlobalTheory.FrameUnif.Tests.thetaData_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:57:40.601597+00:00
-- url     : https://prove2.me/theorems/7193ce79-6f6e-45d8-8dfd-4623800f5fee
-- title:
--   Tests: theta Data of
-- statement:
--   The Tests construction uses the theta Data of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ExistenceOfLattices/PowFourComplementaryModEight.lean#L120-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ExistenceOfLattices/PowFourComplementaryModEight.lean#L120-L142

import Mathlib
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_e5.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PowFourComplementaryModEight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameUnif GlobalTheory.FrameUnif.Tests
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}

theorem GlobalTheory.FrameUnif.Tests.thetaData_of {g : ℕ} (e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ))
    (F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1))
    (M : ModelsOf F r) (k : Fin F.n) (Pf : Frame (M.X k).Ψ r → ((F.Di k).La →+ (Fin g → ℂ)))
    (per : IsPerFr e F M k Pf) (m : ℕ) (co : (Fin m → ℂ) ≃L[ℂ] Frame (M.X k).Ψ r)
    (ho : IsOpen (M.X k).dom) (hc : IsPreconnected (M.X k).dom)
    (holPer : IsHolPeriods (F.Di k) (fun j => relab c σ (e j).1) (co ⁻¹' (M.X k).dom) (fun b => Pf (co b)))
    (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] (F.Di k).La)
    (sympl : ∀ a a', (F.Di k).EF (bas a) (bas a') = -omegaStd a a')
    (adapt : (∀ i, ∃ v, H.w0 ^ 4 • bas (Pi.single (Sum.inl i) 1) = bas (Pi.single (Sum.inl i) 1) + (8 : ℕ) • v) ∧
      ∀ i, ∃ v, H.w0 ^ 4 • bas (Pi.single (Sum.inr i) 1) = (8 : ℕ) • v)
    (h ta : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ)
    (norm : ∀ b ∈ co ⁻¹' (M.X k).dom, IsUnit (h b).det ∧ (ta b).IsSymm ∧ ((ta b).map Complex.im).PosDef ∧ ∀ i,
      h b *ᵥ Pf (co b) (bas (Pi.single (Sum.inl i) 1)) = Pi.single i 1 ∧
      h b *ᵥ Pf (co b) (bas (Pi.single (Sum.inr i) 1)) = ta b *ᵥ Pi.single i 1)
    (hol : ∀ i j, DifferentiableOn ℂ (fun b => h b i j) (co ⁻¹' (M.X k).dom) ∧
      DifferentiableOn ℂ (fun b => ta b i j) (co ⁻¹' (M.X k).dom)) :
    Nonempty (ThetaData e F M k) := by sorry

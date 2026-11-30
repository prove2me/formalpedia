-- Prove2me | Theorems.hex_94.hex_e6.Thm_GlobalTheory_HL_PhaseProduct_main
-- name    : GlobalTheory.HL.PhaseProduct.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T12:08:50.836234+00:00
-- url     : https://prove2.me/theorems/94e62050-e8cd-5f45-a086-e550d0296fed
-- title:
--   Phase Product: main
-- statement:
--   The Phase Product construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PsiOfEq.lean#L91-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PsiOfEq.lean#L91-L126

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_70.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinprodPsiEEqExpTrace
import Definitions.hex_99.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiOfEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.PhaseProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}

theorem GlobalTheory.HL.PhaseProduct.main {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
    (A : Places F E sig) (r k : ℕ) (G : GFrames A r k) [StarRing E] (hCM : Formalism.BasicNotions.CMData F E)
    (hsig : ∀ x, sig x = star x) (δ : ∀ p, ((A.loc p).Fp)ˣ) (g : ℕ) (hg : g ≠ 0)
    (h1 : ∀ p y, (A.L p).psi0 y = (A.loc p).psiE
      (-(y * algebraMap (A.loc p).Fp (A.loc p).Ep ((δ p : (A.loc p).Fp))⁻¹)))
    (h2 : ∀ p, (G.c p : (A.loc p).Fp) * g = δ p * (G.S p).th)
    (n : G.GLV) (m : ∀ p, (G.S p).GLV) (hx : ∀ p, A.Ext p n (m p)) :
    (∏ᶠ p, (G.S p).psi (m p) = Complex.exp (-(2 * Real.pi * Complex.I *
      ((Algebra.trace ℚ E ((∑ a : Fin r, ∑ i, ∑ j, n (G.f a.succ) i * G.Hm i j * sig (G.es a j)) / g) : ℚ) : ℂ)))) ∧
    (∏ᶠ p, (G.S p).psi' (m p) = Complex.exp (-(2 * Real.pi * Complex.I *
      ((Algebra.trace ℚ E ((∑ a : Fin r, ∑ i, ∑ j, n (G.f' a.succ) i * G.Hm i j * sig (G.es' a j)) / g) : ℚ) : ℂ)))) ∧
    {p | (G.S p).psi (m p) ≠ 1 ∨ (G.S p).psi' (m p) ≠ 1}.Finite := by sorry

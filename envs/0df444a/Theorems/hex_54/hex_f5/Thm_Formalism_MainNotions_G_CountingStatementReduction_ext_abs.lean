-- Prove2me | Theorems.hex_54.hex_f5.Thm_Formalism_MainNotions_G_CountingStatementReduction_ext_abs
-- name    : Formalism.MainNotions.G.CountingStatementReduction.ext_abs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:31:45.491783+00:00
-- url     : https://prove2.me/theorems/54f54abd-d750-5787-b3a5-95202e2ec73b
-- title:
--   Counting Statement Reduction: ext abs
-- statement:
--   The Counting Statement Reduction construction uses the ext abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1990-L2134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1990-L2134

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.ext_abs {r n : ℕ} (E : GLOps r K V) (φ : Fin n → Fin r) (hE : IsGLRep E)
    (hE' : IsGLRep (fun a b => E (φ a) (φ b) : GLOps n K V))
    (hT' : (⨆ mu : Fin n → ℤ, isoSub (fun a b => E (φ a) (φ b) : GLOps n K V) mu) = ⊤)
    (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ a b x y, B (E a b x) y = B x (E b a y))
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (la : Fin r → ℤ) (e' : Module.End K V)
    (he' : IsIsoProjSet (fun a b => E (φ a) (φ b) : GLOps n K V) {la ∘ φ} e') :
    ∃ P : Module.End K V, P * P = P ∧
      LinearMap.range P = weightSp E la ⊓ hwK (fun a b => E (φ a) (φ b) : GLOps n K V) ∧
      LinearMap.ker P ⊓ weightSp E la = lowIm (fun a b => E (φ a) (φ b) : GLOps n K V) ⊓ weightSp E la ∧
      (∀ F ∈ weightSp E la, ∀ G ∈ weightSp E la, B (P F) G = B F (P G)) ∧
      ∀ F ∈ weightSp E la, P F = e' F := by sorry

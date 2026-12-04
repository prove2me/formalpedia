-- Prove2me | Theorems.hex_54.hex_1d.Thm_GlobalTheory_ToricRational_finPart_mem
-- name    : GlobalTheory.ToricRational.finPart_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:03:10.725533+00:00
-- url     : https://prove2.me/theorems/541d3412-5aa5-5991-bc84-68c86c87870a
-- title:
--   Toric Rational: fin Part mem
-- statement:
--   The Toric Rational construction uses the fin Part mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValApplySubLtOne.lean#L315-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValApplySubLtOne.lean#L315-L380

import Mathlib
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_b4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubringIntegralClosureCompleteDVR
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Definitions.hex_6f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValApplySubLtOne
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual GlobalTheory.CMVal GlobalTheory.HeckeGal IsLocalRing
open GlobalTheory GlobalTheory.ToricRational
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.ToricRational.finPart_mem {I : Type} [Fintype I] {φ : I → E →+* ℂ} {m : I → ℤ} {χ : HChar E} (hm : HasInf χ φ m) {c : Ideal (OF E)}
    (hc : c ≠ ⊥) [Finite (PicO c)] (hu : ∀ y ∈ hatOUnits c, finPart χ y = 1) (M : Subfield ℂ)
    (hE : ∀ (σ : E →+* ℂ) (x : E), σ x ∈ M) (S : Finset (HeightOneSpectrum (𝓞 E))) (hS : ∀ P ∉ S, (χ.val P : ℂ) ∈ M)
    (y : (Af E)ˣ) : (finPart χ y : ℂ) ∈ M := by sorry

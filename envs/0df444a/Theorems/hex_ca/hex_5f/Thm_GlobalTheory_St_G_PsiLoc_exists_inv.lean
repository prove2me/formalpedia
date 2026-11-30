-- Prove2me | Theorems.hex_ca.hex_5f.Thm_GlobalTheory_St_G_PsiLoc_exists_inv
-- name    : GlobalTheory.St.G.PsiLoc.exists_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:10:42.774581+00:00
-- url     : https://prove2.me/theorems/ca5ff846-d207-540e-a484-9db693a202ff
-- title:
--   Psi Loc: exists inv
-- statement:
--   The Psi Loc construction uses the exists inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StandardAdditiveCharacterLocalNeOneSplitPrime.lean#L132-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StandardAdditiveCharacterLocalNeOneSplitPrime.lean#L132-L162

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_7a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardAdditiveCharacterLocalNeOneSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.PsiLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.St.G.PsiLoc.exists_inv (v : HeightOneSpectrum (𝓞 F)) {p q : ℕ} (hpq : p.Coprime q) (hv : (p : 𝓞 F) ∈ v.asIdeal) :
    ∃ u ∈ intV E v, (q : E ⊗[F] v.adicCompletion F) * u = 1 := by sorry

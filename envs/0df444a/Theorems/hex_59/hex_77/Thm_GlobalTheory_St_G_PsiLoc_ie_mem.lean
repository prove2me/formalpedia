-- Prove2me | Theorems.hex_59.hex_77.Thm_GlobalTheory_St_G_PsiLoc_ie_mem
-- name    : GlobalTheory.St.G.PsiLoc.ie_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:22:36.148675+00:00
-- url     : https://prove2.me/theorems/59774496-e9ef-5f5b-bb95-6e70ce0ed562
-- title:
--   Psi Loc: ie mem
-- statement:
--   The Psi Loc construction uses the ie mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StandardAdditiveCharacterLocalNeOneSplitPrime.lean#L103-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StandardAdditiveCharacterLocalNeOneSplitPrime.lean#L103-L125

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

theorem GlobalTheory.St.G.PsiLoc.ie_mem (v : HeightOneSpectrum (𝓞 F)) {a : E ⊗[F] v.adicCompletion F} (ha : a ∈ intV E v) :
    Formalism.UG.P.afsplitIE v a ∈ OAd F E := by sorry

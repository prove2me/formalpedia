-- Prove2me | Theorems.hex_74.hex_cb.Thm_GlobalTheory_IntCuspLat_exists_smul_nonneg_of_span
-- name    : GlobalTheory.IntCuspLat.exists_smul_nonneg_of_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:47:57.879477+00:00
-- url     : https://prove2.me/theorems/74cb7c98-5f94-5645-9233-5d4b69022710
-- title:
--   Int Cusp Lat: exists smul nonneg of span
-- statement:
--   The Int Cusp Lat construction uses the exists smul nonneg of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulNonnegOfSpan.lean#L57-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulNonnegOfSpan.lean#L57-L93

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_80.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FgLatOfOfLowerBound
import Definitions.hex_03.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulNonnegOfShortRule
import Definitions.hex_3d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnfoldingConstantTermsAgreeAtGoodEmbeddings
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormsLeSpanShortThetaSeries
import Definitions.hex_80.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormsVanishingOffFramesLeSpanShortTheta
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulNonnegOfSpan
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.IntCuspLat
variable {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra K R] [Algebra (𝓞 K) R]
  [IsScalarTower (𝓞 K) K R] {Vs : HeightOneSpectrum (𝓞 K) → Set (R → EReal)}

theorem GlobalTheory.IntCuspLat.exists_smul_nonneg_of_span (hV : ∀ la, ∀ v ∈ Vs la, IsVal la v) (Gen : ℕ → Set R) {f : R}
    (hf : ∀ b, 0 < b → f ∈ Submodule.span K (Gen b))
    (hG : ∀ b, 0 < b → ∀ g ∈ Gen b, ∃ (t : K) (N : ℕ), t ≠ 0 ∧ 0 < N ∧ ∀ la (ℓ : ℕ), ℓ.Prime →
      (ℓ : 𝓞 K) ∈ la.asIdeal → (ℓ ∣ b ∨ ¬ ℓ ∣ N) → ∀ v ∈ Vs la, 0 ≤ v (t • g)) :
    ∃ s : 𝓞 K, s ≠ 0 ∧ ∀ la, ∀ v ∈ Vs la, 0 ≤ v (s • f) := by sorry

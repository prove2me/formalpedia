-- Prove2me | Theorems.hex_a2.hex_11.Thm_GlobalTheory_TruncFix_fix_off_bad
-- name    : GlobalTheory.TruncFix.fix_off_bad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:08:59.705403+00:00
-- url     : https://prove2.me/theorems/a211a45b-74ba-5efc-a89c-79bd0b561758
-- title:
--   Trunc Fix: fix off bad
-- statement:
--   The Trunc Fix construction uses the fix off bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactOpenPlacesStable.lean#L147-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactOpenPlacesStable.lean#L147-L172

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_ad.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedPlacesInvariantStatement
import Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedPlacesSphericalStatement
import Definitions.hex_bc.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedIdempotentTendstoStatement
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorsFormOneStatement
import Definitions.hex_8f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStabilizerInertSphereStatement
import Definitions.hex_66.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenPlacesStable
import Theorems.hex_49.hex_d1.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_transpose
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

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
noncomputable section
open GlobalTheory GlobalTheory.TruncFix

theorem GlobalTheory.TruncFix.fix_off_bad : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∃ S₀ : Finset (Pl F), ∀ (S T : Finset (Pl F)) (k : UA σ G.W.J), S₀ ⊆ S → T ⊆ S →
      (∀ u : AF F, At (evI F) u → u • (mat k - 1) = 0) →
      (∀ w ∈ S, ∀ u : AF F, At (evFin F w) u → u • (mat k - 1) = 0) →
      (∀ w, w ∉ S → ∀ γ, (γ * Matrix.transpose (mat k) ∈ latAtV G.V G.W w ↔ γ ∈ latAtV G.V G.W w)) →
      (∀ w, w ∉ S → ∀ γ, (γ * Matrix.transpose (mat k) ∈ latAtV G.V' G.W w ↔ γ ∈ latAtV G.V' G.W w)) →
      (∀ (f : SInf F (Fin a × Fin (a + a'))) (φ : ∀ w : Pl F, (Fin a × Fin (a + a') → Fv F w) → ℂ),
        (∀ w, φ w ∈ SB (Fin a × Fin (a + a') → Fv F w)) → (∀ w ∉ T, φ w = G.M.vac w) →
        om (1, k) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) ∧
      (∀ (f : SInf F (Fin a' × Fin (a + a'))) (φ : ∀ w : Pl F, (Fin a' × Fin (a + a') → Fv F w) → ℂ),
        (∀ w, φ w ∈ SB (Fin a' × Fin (a + a') → Fv F w)) → (∀ w ∉ T, φ w = G.M'.vac w) →
        om' (1, k) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) := by sorry

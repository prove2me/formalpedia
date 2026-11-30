-- Prove2me | Theorems.hex_82.hex_9b.Thm_GlobalTheory_Ker_CutAt_exists_cut
-- name    : GlobalTheory.Ker.CutAt.exists_cut
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:16:32.015694+00:00
-- url     : https://prove2.me/theorems/829b086f-6bf2-5a83-8cbf-8cba02decae0
-- title:
--   Cut At: exists cut
-- statement:
--   The Cut At construction uses the exists cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsRationalRealTrivialAtCongruentFactor.lean#L39-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsRationalRealTrivialAtCongruentFactor.lean#L39-L145

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_bf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupport
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_b9.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalRealTrivialAtCongruentFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.CutAt
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep GlobalTheory.UnRep.SplitRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.Ker.CutAt.exists_cut (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (hG : IsHermForm c G)
    (h2 : Module.finrank F E = 2) (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG)
    (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (M : ℕ) (hM : 0 < M)
    (g : GL (Fin n) (RA F E)) (hg : IsUnA c G g.1) :
    ∃ (γ : GL (Fin n) E) (h k : GL (Fin n) (RA F E)) (e : FiniteAdeleRing (𝓞 F) F),
      IsUnE c G γ.1 ∧ IsUnA c G h.1 ∧ IsUnA c G k.1 ∧ g.1 = fm F γ.1 * h.1 * k.1 ∧
      (∀ v : HeightOneSpectrum (𝓞 F), I ≤ v.asIdeal → e v = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ I ≤ v.asIdeal → e v = 0) ∧
      (e ⊗ₜ[F] (1 : E) : RA F E) • (h.1 - 1) = 0 ∧ (e ⊗ₜ[F] (1 : E) : RA F E) • (k.1 - 1) = k.1 - 1 ∧
      (∀ z ∈ hat F (L : Set (Fin n → E)), ∃ w ∈ hat F (L : Set (Fin n → E)), k.1 *ᵥ z - z = M • w) ∧
      ∀ z ∈ hat F (L : Set (Fin n → E)), (k⁻¹).1 *ᵥ z ∈ hat F (L : Set (Fin n → E)) := by sorry

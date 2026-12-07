-- Prove2me | Theorems.hex_aa.hex_5c.Thm_GlobalTheory_FinFinite_rho_shiftA_pureA_finite
-- name    : GlobalTheory.FinFinite.rho_shiftA_pureA_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:21:09.497375+00:00
-- url     : https://prove2.me/theorems/aa5cba91-6a00-5da2-9ce0-6386f8e0cb1e
-- title:
--   Fin Finite: rho shift A pure A finite
-- statement:
--   The Fin Finite construction uses the rho shift A pure A finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeASchwartzTripleSecond.lean#L102-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeASchwartzTripleSecond.lean#L102-L186

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_46.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensEqZero
import Definitions.hex_32.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBlockVanishing
import Definitions.hex_90.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleSecond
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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FinFinite
open GlobalTheory.HeisSchA
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.FinFinite.rho_shiftA_pureA_finite : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ g ∈ SB (Fin (b + 2) × Fin (b + 2 + a') → FiniteAdeleRing (𝓞 F) F), ∀ m : ℕ, 0 < m →
      ∃ (r : ℕ) (gs : Fin r → (Fin (b + 2) × Fin (b + 2 + a') → FiniteAdeleRing (𝓞 F) F) → ℂ),
        (∀ j, gs j ∈ SB (Fin (b + 2) × Fin (b + 2 + a') → FiniteAdeleRing (𝓞 F) F)) ∧
        ∀ l : (AE F E)ˣ, (∀ i v, evFin F v ((m : AF F) * GlobalTheory.IdeleDecay.coord F E l.1 i) ∈ v.adicCompletionIntegers F) →
          ∃ j, ∀ f : SInf F (Fin (b + 2) × Fin (b + 2 + a')),
            G.M.co.rho B.ψ (shiftA H H' l) (pureA F f g) =
              G.M.co.rho B.ψ (((pairA F 1 0 : AF F) • l.1) • Matrix.vecMulVec (incV F H.x) (incV F H'.y)) (pureA F f (gs j)) := by sorry

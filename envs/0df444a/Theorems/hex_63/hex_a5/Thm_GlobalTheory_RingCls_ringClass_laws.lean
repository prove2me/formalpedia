-- Prove2me | Theorems.hex_63.hex_a5.Thm_GlobalTheory_RingCls_ringClass_laws
-- name    : GlobalTheory.RingCls.ringClass_laws
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:39:41.656139+00:00
-- url     : https://prove2.me/theorems/63a583a1-fde8-5965-aac7-a51cf5e47917
-- title:
--   Ring Cls: ring Class laws
-- statement:
--   The Ring Cls construction uses the ring Class laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRingClassHost.lean#L317-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRingClassHost.lean#L317-L335

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.HeckeGal Filter Topology
open GlobalTheory GlobalTheory.RingCls

theorem GlobalTheory.RingCls.ringClass_laws (hA : GlobalTheory.Published.GlobalArtinReciprocity) (E Ω : Type) [Field E] [NumberField E]
    [IsTotallyComplex E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (c : Ω ≃+* Ω) (l : ℕ) (hl : l.Prime) :
    (∀ Q : Finset (HeightOneSpectrum (𝓞 E)), Finite (RingClass c l Q)) ∧
    (∀ (Q : Finset (HeightOneSpectrum (𝓞 E))) (x : RingClass c l Q), ∃ n : ℕ, x ^ (l ^ n) = 1) ∧
    (∀ Q : Finset (HeightOneSpectrum (𝓞 E)), Function.Surjective (art c l Q)) ∧
    (∀ Q : Finset (HeightOneSpectrum (𝓞 E)), IsOpen ((art c l Q).ker : Set (G E Ω))) ∧
    (∀ Q : Finset (HeightOneSpectrum (𝓞 E)), AntiHom c (art c l Q)) ∧
    (∀ (Q : Finset (HeightOneSpectrum (𝓞 E))) v, v ∉ Q → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
      ∀ σ ∈ Ine (F := E) A, art c l Q σ = 1) ∧
    (∀ Q : Finset (HeightOneSpectrum (𝓞 E)), (∀ v ∈ Q, v ∉ placesOver E l) → ∀ (B : Type) [CommGroup B] [Finite B],
      (∀ x : B, ∃ n : ℕ, x ^ (l ^ n) = 1) → ∀ φ : G E Ω →* B, IsOpen (φ.ker : Set (G E Ω)) → AntiHom c φ →
      (∀ v, v ∉ Q → ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ σ ∈ Ine (F := E) A, φ σ = 1) →
      ∃ f : RingClass c l Q →* B, f.comp (art c l Q) = φ) ∧
    ∀ (Q Q' : Finset (HeightOneSpectrum (𝓞 E))) (h : Q' ⊆ Q), (res c l Q Q' h).comp (art c l Q) = art c l Q' := by sorry

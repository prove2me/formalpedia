-- Prove2me | Theorems.hex_d6.hex_fc.Thm_GlobalTheory_RingCls_exists_ringClass_host
-- name    : GlobalTheory.RingCls.exists_ringClass_host
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:37:18.747446+00:00
-- url     : https://prove2.me/theorems/d6fce5f5-f845-5459-a179-d931b0bddaa2
-- title:
--   Ring Cls: exists ring Class host
-- statement:
--   The Ring Cls construction uses the exists ring Class host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRingClassHost.lean#L337-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRingClassHost.lean#L337-L358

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

theorem GlobalTheory.RingCls.exists_ringClass_host (hA : GlobalTheory.Published.GlobalArtinReciprocity) (R : Ranks) (H : Host R) (what₂ : Rows.Data R)
    (N : NData R H what₂) (cc : N.Om ≃+* N.Om) (Tw : Type) (l : Tw → ℕ) [lPrime : ∀ i, Fact (l i).Prime] :
    ∃ (C : Tw → Finset (HeightOneSpectrum (𝓞 H.E)) → Type) (_ : ∀ i Q, CommGroup (C i Q))
      (_ : ∀ i Q, Fintype (C i Q)) (art : ∀ i Q, G H.E N.Om →* C i Q)
      (res : ∀ i (Q Q' : Finset (HeightOneSpectrum (𝓞 H.E))), Q' ⊆ Q → (C i Q →* C i Q')),
      (∀ i Q (x : C i Q), ∃ n : ℕ, x ^ (l i ^ n) = 1) ∧
      (∀ i Q, Function.Surjective (art i Q)) ∧
      (∀ i Q, IsOpen ((art i Q).ker : Set (G H.E N.Om))) ∧
      (∀ i Q, AntiHom cc (art i Q)) ∧
      (∀ i Q v, v ∉ Q → ∀ A : ValuationSubring N.Om, IsPlaceOver A v → ∀ σ ∈ Ine (F := H.E) A, art i Q σ = 1) ∧
      (∀ i Q, (∀ v ∈ Q, v ∉ placesOver H.E (l i)) → ∀ (A' : Type) [CommGroup A'] [Finite A'],
        (∀ x : A', ∃ n : ℕ, x ^ (l i ^ n) = 1) → ∀ φ : G H.E N.Om →* A',
        IsOpen (φ.ker : Set (G H.E N.Om)) → AntiHom cc φ →
        (∀ v, v ∉ Q → ∀ A : ValuationSubring N.Om, IsPlaceOver A v → ∀ σ ∈ Ine (F := H.E) A, φ σ = 1) →
        ∃ f : C i Q →* A', f.comp (art i Q) = φ) ∧
      ∀ i Q Q' (h : Q' ⊆ Q), (res i Q Q' h).comp (art i Q) = art i Q' := by sorry

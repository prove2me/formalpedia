-- Prove2me | Theorems.hex_b0.hex_c1.Thm_GlobalTheory_PDivGroup_frobenius_verschiebung
-- name    : GlobalTheory.PDivGroup.frobenius_verschiebung
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:42.990158+00:00
-- url     : https://prove2.me/theorems/b0c19d52-bfb6-57c4-916b-0ffd5af3d4ab
-- title:
--   PDiv Group: frobenius verschiebung
-- statement:
--   The PDiv Group construction uses the frobenius verschiebung property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L308-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L308-L357

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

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
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
variable (h : (p : R) = 0) (G : PDivGroup p R)
variable {G}
variable (G)

theorem GlobalTheory.PDivGroup.frobenius_verschiebung (p : ℕ) [Fact p.Prime] :
    (∀ ⦃R : Type⦄ [CommRing R] (h : (p : R) = 0) (G : PDivGroup p R),
      relFrob h G ≫ verschiebung h G = (p : ℤ_[p]) • 𝟙 G ∧
      verschiebung h G ≫ relFrob h G = (p : ℤ_[p]) • 𝟙 (frobTwist h G) ∧
      (∀ (H : PDivGroup p R) (f : G ⟶ H), (p : ℤ_[p]) • f = 0 → f = 0) ∧
      (∀ v : frobTwist h G ⟶ G, relFrob h G ≫ v = (p : ℤ_[p]) • 𝟙 G → v = verschiebung h G) ∧
      (∀ (H : PDivGroup p R) (f : G ⟶ H), f ≫ relFrob h H = relFrob h G ≫ frobTwistMap h f ∧
        frobTwistMap h f ≫ verschiebung h H = verschiebung h G ≫ f) ∧
      (∀ ⦃S : Type⦄ [CommRing S] (h' : (p : S) = 0) (σ : R →+* S) (G' : PDivGroup p S)
        (s : SemiHom σ G' G) (n : ℕ),
        (∀ x, s.app n ((relFrob h G).app n x) = (relFrob h' G').app n ((s.frobTwist h h').app n x)) ∧
        ∀ a, (s.frobTwist h h').app n ((verschiebung h G).app n a) =
          (verschiebung h' G').app n (s.app n a)) ∧
      (∀ (S : Type) [CommRing S] [Algebra R S] (h' : (p : S) = 0),
        relFrob h' (G.baseChange S) ≫ (frobTwistBaseChange h G h').hom =
          baseChangeMap S (relFrob h G) ∧
        (frobTwistBaseChange h G h').hom ≫ baseChangeMap S (verschiebung h G) =
          verschiebung h' (G.baseChange S)) ∧
      rigExtMap (relFrob h G) ∘ₗ (frobTwist h G).rigOfOmega = 0 ∧
      vecExtMap (verschiebung h G) = 0 ∧
      (∀ (r : R) (x : G.RigExt),
        rigExtMap (relFrob h G) (r • (frobProj h G).rig x) = r • (absFrob h G).rig x)) ∧
    ∀ (k : Type) [Field k] [CharP k p] [PerfectRing k p],
      (∃ (M : PDivGroup p k → ModuleCat.{0} (WittVector p k))
        (map : ∀ G H : PDivGroup p k, (G ⟶ H) →+ (M H →ₗ[WittVector p k] M G))
        (red : ∀ G : PDivGroup p k,
          M G →ₛₗ[(WittVector.constantCoeff : WittVector p k →+* k)] G.RigExt),
        (∀ G : PDivGroup p k, Module.Free (WittVector p k) (M G) ∧
          Module.Finite (WittVector p k) (M G) ∧
          Module.finrank (WittVector p k) (M G) = G.height ∧ Function.Surjective (red G) ∧
          (∀ m, red G m = 0 ↔ ∃ n, m = p • n) ∧ map G G (𝟙 G) = LinearMap.id) ∧
        (∀ (G H K : PDivGroup p k) (f : G ⟶ H) (g : H ⟶ K),
          map G K (f ≫ g) = map G H f ∘ₗ map H K g) ∧
        ∀ (G H : PDivGroup p k) (f : G ⟶ H) (m : M H),
          red G (map G H f m) = PDivGroup.rigExtMap f (red H m)) →
      (∀ (G H : PDivGroup p k) (f : G ⟶ H) (g : H ⟶ G), f ≫ g = (p : ℤ_[p]) • 𝟙 G →
        g ≫ f = (p : ℤ_[p]) • 𝟙 H → LinearMap.ker (rigExtMap f) = LinearMap.range (rigExtMap g)) ∧
      ∀ (h : (p : k) = 0) (G : PDivGroup p k),
        LinearMap.ker (rigExtMap (relFrob h G)) = LinearMap.range (rigExtMap (verschiebung h G)) ∧
        LinearMap.ker (rigExtMap (verschiebung h G)) = LinearMap.range (rigExtMap (relFrob h G)) := by sorry

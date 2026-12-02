-- Prove2me | Theorems.hex_85.hex_3e.Thm_P2M_GlobalTheory_cohOn_pull___e7001f6300cf
-- name    : P2M_GlobalTheory_cohOn_pull___e7001f6300cf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:22:29.117193+00:00
-- url     : https://prove2.me/theorems/853e7f2a-7b1c-5bfd-90d2-0f375539ce75
-- title:
--   P2 M Global Theory coh On pull   e7001f6300cf: P2 M Global Theory coh On pull   e7001f6300cf
-- statement:
--   The P2 M Global Theory coh On pull   e7001f6300cf construction uses the P2 M Global Theory coh On pull   e7001f6300cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/HigherDirectImagesVanishOfIsAffineHom.lean#L146-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/HigherDirectImagesVanishOfIsAffineHom.lean#L146-L154

import Mathlib
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfAcyclic
import Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SubsingletonOfSheafPullback
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X Y : Scheme.{u}} {g : Y ⟶ X}
variable {F F' : X.Modules} {G G' : Y.Modules}
variable {R : Type v} [CommRing R] [Algebra R Γ(X, ⊤)] {S : Type t} [CommRing S]
  [Algebra S Γ(Y, ⊤)] {σ : R →+* S}
  (hσ : ∀ r, g.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap S Γ(Y, ⊤) (σ r))
variable (φ : F ⟶ (Scheme.Modules.pushforward g).obj G) {V V' : X.Opens} {W W' : Y.Opens} {n : ℕ}

theorem P2M_GlobalTheory_cohOn_pull___e7001f6300cf {A : ShortComplex X.Modules} {B : ShortComplex Y.Modules}
    (hA : A.ShortExact) (hB : B.ShortExact) (ψ : A ⟶ B.map (Scheme.Modules.pushforward g))
    (h : W ≤ g ⁻¹ᵁ V) (x : cohOn A.X₃ V n) :
    cohOn.pull hσ (G := B.X₁) ψ.τ₁ h (n + 1) (cohOn.δ R hA V n x) =
      cohOn.δ S hB W n (cohOn.pull hσ (G := B.X₃) ψ.τ₃ h n x) := by sorry

alias «GlobalTheory».«cohOn».«pull_δ» := P2M_GlobalTheory_cohOn_pull___e7001f6300cf

-- Prove2me | Theorems.hex_a0.hex_ff.Thm_P2M_GlobalTheory_cohOn_toH__pull_eaeb17a43a22
-- name    : P2M_GlobalTheory_cohOn_toH__pull_eaeb17a43a22
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:42:48.310653+00:00
-- url     : https://prove2.me/theorems/a0ff1361-d9ad-5768-80cb-b04067d103d8
-- title:
--   P2 M Global Theory coh On to H  pull eaeb17a43a22: P2 M Global Theory coh On to H  pull eaeb17a43a22
-- statement:
--   The P2 M Global Theory coh On to H  pull eaeb17a43a22 construction uses the P2 M Global Theory coh On to H  pull eaeb17a43a22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/HigherDirectImagesVanishOfIsAffineHom.lean#L107-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/HigherDirectImagesVanishOfIsAffineHom.lean#L107-L110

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

theorem P2M_GlobalTheory_cohOn_toH__pull_eaeb17a43a22 (h : W ≤ g ⁻¹ᵁ V) (x : cohOn F V n) :
    cohOn.toH' G W n (cohOn.pull hσ φ h n x) =
      SheafPull.pull.{u, u} g.base (toAbSheafPush φ) n (homOfLE h) (cohOn.toH' F V n x) := by sorry

alias «GlobalTheory».«cohOn».«toH'_pull» := P2M_GlobalTheory_cohOn_toH__pull_eaeb17a43a22

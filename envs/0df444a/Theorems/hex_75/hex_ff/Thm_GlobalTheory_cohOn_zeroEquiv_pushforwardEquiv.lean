-- Prove2me | Theorems.hex_75.hex_ff.Thm_GlobalTheory_cohOn_zeroEquiv_pushforwardEquiv
-- name    : GlobalTheory.cohOn.zeroEquiv_pushforwardEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:11:20.443001+00:00
-- url     : https://prove2.me/theorems/75ff697f-3a46-5a47-b800-8479390becd8
-- title:
--   coh On: zero Equiv pushforward Equiv
-- statement:
--   The coh On construction uses the zero Equiv pushforward Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/HigherDirectImagesVanishOfIsAffineHom.lean#L216-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/HigherDirectImagesVanishOfIsAffineHom.lean#L216-L221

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
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] [Algebra R Γ(Y, ⊤)]
  (hg : ∀ r, g.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y, ⊤) r)
variable [IsAffineHom g] (G : Y.Modules) [G.IsQuasicoherent]

theorem GlobalTheory.cohOn.zeroEquiv_pushforwardEquiv (V : X.Opens)
    (x : cohOn ((Scheme.Modules.pushforward g).obj G) V 0) :
    sectionsOn.toΓ G (g ⁻¹ᵁ V) (cohOn.zeroEquiv R G _ (cohOn.pushforwardEquiv R hg G V 0 x)) =
      sectionsOn.toΓ _ V (cohOn.zeroEquiv R _ V x) := by sorry

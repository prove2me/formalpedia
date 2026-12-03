-- Prove2me | Theorems.hex_8f.hex_e1.Thm_GlobalTheory_cohOn_pushforwardEquiv_map
-- name    : GlobalTheory.cohOn.pushforwardEquiv_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:36:06.773054+00:00
-- url     : https://prove2.me/theorems/8fe141c7-b725-53b0-a15a-8c934f9d483c
-- title:
--   coh On: pushforward Equiv map
-- statement:
--   The coh On construction uses the pushforward Equiv map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/HigherDirectImagesVanishOfIsAffineHom.lean#L208-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/HigherDirectImagesVanishOfIsAffineHom.lean#L208-L214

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
variable {G}

theorem GlobalTheory.cohOn.pushforwardEquiv_map {G' : Y.Modules} [G'.IsQuasicoherent] (s : G ⟶ G')
    (V : X.Opens) (n : ℕ) (x : cohOn ((Scheme.Modules.pushforward g).obj G) V n) :
    cohOn.pushforwardEquiv R hg G' V n
        (cohOn.map R ((Scheme.Modules.pushforward g).map s) V n x) =
      cohOn.map R s (g ⁻¹ᵁ V) n (cohOn.pushforwardEquiv R hg G V n x) := by sorry

-- Prove2me | Theorems.hex_50.hex_10.Thm_UpperTheory_V_Pa_Det_omDense
-- name    : UpperTheory.V.Pa.Det.omDense
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:11:14.787369+00:00
-- url     : https://prove2.me/theorems/5010c250-70f8-5f67-90c4-4aaf784f2488
-- title:
--   Det: om Dense
-- statement:
--   The Det construction uses the om Dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/OmDense.lean#L66-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/OmDense.lean#L66-L87

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Definitions.hex_76.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_OmDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa

theorem UpperTheory.V.Pa.Det.omDense :
    ∀ {l : ℕ} [Fact l.Prime] {F : GFrame l} {n h : ℕ} (x : Fin h → NP F n), (∀ i, (x i).N3) → (F.G' : Set F.G₀) ⊆ closure {σ : F.G₀ | σ ∈ F.G' ∧ ∀ i, ((mat (x i).ρ σ).charpoly.map (algebraMap (x i).A (FractionRing (x i).A))).Separable} := by sorry

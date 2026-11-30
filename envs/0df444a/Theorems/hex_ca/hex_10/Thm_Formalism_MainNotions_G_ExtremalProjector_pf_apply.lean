-- Prove2me | Theorems.hex_ca.hex_10.Thm_Formalism_MainNotions_G_ExtremalProjector_pf_apply
-- name    : Formalism.MainNotions.G.ExtremalProjector.pf_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:55:33.971353+00:00
-- url     : https://prove2.me/theorems/ca1049fe-8e86-596f-af04-4fd9a1801e6c
-- title:
--   Extremal Projector: pf apply
-- statement:
--   The Extremal Projector construction uses the pf apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L15-L22

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_2a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestTruncOfNil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem Formalism.MainNotions.G.ExtremalProjector.pf_apply (E : GLOps n K V) (a b : Fin n) (c T : ℕ) (x : V) :
    pf E a b c T x = ∑ k ∈ Finset.range (T + 1),
      ((-1 : K) ^ k / ((Nat.choose (c + k) k : ℕ) : K)) •
        (((k.factorial : K)⁻¹) • ((E b a) ^ k) (((k.factorial : K)⁻¹) • ((E a b) ^ k) x)) := by sorry

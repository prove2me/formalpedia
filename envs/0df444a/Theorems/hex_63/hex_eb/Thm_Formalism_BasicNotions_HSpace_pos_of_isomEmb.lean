-- Prove2me | Theorems.hex_63.hex_eb.Thm_Formalism_BasicNotions_HSpace_pos_of_isomEmb
-- name    : Formalism.BasicNotions.HSpace.pos_of_isomEmb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:30:39.909199+00:00
-- url     : https://prove2.me/theorems/63ebf195-43b9-55a5-a014-9eabd03fc099
-- title:
--   HSpace: pos of isom Emb
-- statement:
--   The HSpace construction uses the pos of isom Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/PosOfIsomEmb.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/PosOfIsomEmb.lean#L13-L27

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.BasicNotions.HSpace.pos_of_isomEmb (A B : HSpace E) (ι : A.V →ₗ[E] B.V) (hι : HSpace.IsIsomEmb A B ι)
    (hA : A.SigOK) (hB : B.SigOK) (τ : E →+* ℂ) (hτ : ∀ a, τ (star a) = starRingEnd ℂ (τ a))
    (hdef : A.sig τ = (A.rank, 0) ∨ A.sig τ = (0, A.rank)) (hlt : (B.sig τ).2 < A.rank) :
    A.sig τ = (A.rank, 0) := by sorry

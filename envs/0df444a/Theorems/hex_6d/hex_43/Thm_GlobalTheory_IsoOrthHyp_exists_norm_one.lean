-- Prove2me | Theorems.hex_6d.hex_43.Thm_GlobalTheory_IsoOrthHyp_exists_norm_one
-- name    : GlobalTheory.IsoOrthHyp.exists_norm_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:12:05.862171+00:00
-- url     : https://prove2.me/theorems/6d430ce1-a5fd-5fe7-a653-cc94062582e1
-- title:
--   Iso Orth Hyp: exists norm one
-- statement:
--   The Iso Orth Hyp construction uses the exists norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsotropicOrthHyp.lean#L12-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsotropicOrthHyp.lean#L12-L36

import Mathlib
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_dd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsotropicOrthHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoOrthHyp
open Matrix

theorem GlobalTheory.IsoOrthHyp.exists_norm_one {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (n : ℕ) (h : S.rank = n)
    (hn : 0 < n) (C : GL (Fin n) E)
    (hC : (C.1.map (starRingEnd E))ᵀ * C.1 = S.gram.reindex (finCongr h) (finCongr h)) :
    ∃ x : S.V, S.hT x x = 1 := by sorry

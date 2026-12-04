-- Prove2me | Theorems.hex_80.hex_a2.Thm_Formalism_MainNotions_DIV_Proofs_excSplit_large
-- name    : Formalism.MainNotions.DIV.Proofs.excSplit_large
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:19:17.815637+00:00
-- url     : https://prove2.me/theorems/80a26ac7-0399-5e42-983c-ac5f8ebb6e4c
-- title:
--   Proofs: exc Split large
-- statement:
--   The Proofs construction uses the exc Split large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ExcSplitOfGMod.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ExcSplitOfGMod.lean#L78-L80

import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_8c.hex_5c.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ExcSplitOfGMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions

theorem Formalism.MainNotions.DIV.Proofs.excSplit_large {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Formalism.MainNotions.J.ExcSplit (Fm.L x i) := by sorry

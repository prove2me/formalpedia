-- Prove2me | Theorems.hex_7f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_jacobi_neg_eq_one
-- name    : Formalism.MainNotions.DIV.Proofs.jacobi_neg_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:21:57.573597+00:00
-- url     : https://prove2.me/theorems/7fbf311f-bf54-4a22-a757-528c5d107c3d
-- title:
--   Proofs: jacobi neg eq one
-- statement:
--   The Proofs construction uses the jacobi neg eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ExcSplitOfGMod.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ExcSplitOfGMod.lean#L15-L24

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

theorem Formalism.MainNotions.DIV.Proofs.jacobi_neg_eq_one {d N : ℕ} (hd : d.Prime) (hd2 : d ≠ 2) (h4 : N % 4 = 1) (hdN : N % d = 1) :
    jacobiSym (-(d : ℤ)) N = 1 := by sorry

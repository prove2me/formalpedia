-- Prove2me | Theorems.hex_67.hex_27.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_lamAt_add__478ce5d43621
-- name    : P2M_Formalism_MainNotions_flipOneThree_Pf_lamAt_add__478ce5d43621
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:05:21.272127+00:00
-- url     : https://prove2.me/theorems/6727b0b4-afb1-5849-8e38-133790423aa1
-- title:
--   P2 M Formalism Main Notions flip One Three Pf lam At add  478ce5d43621: P2 M Formalism Main Notions flip One Three Pf lam At add  478ce5d43621
-- statement:
--   The P2 M Formalism Main Notions flip One Three Pf lam At add  478ce5d43621 construction uses the P2 M Formalism Main Notions flip One Three Pf lam At add  478ce5d43621 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LastNeZero.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LastNeZero.lean#L15-L22

import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
import Definitions.hex_ff.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LastNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem P2M_Formalism_MainNotions_flipOneThree_Pf_lamAt_add__478ce5d43621 {n' m : ℕ} (X Y : Fin n' → Fin (m + 1) → ℤ) (s : Fin n') :
    lamAt (X + Y) s = lamAt X s + lamAt Y s := by sorry

alias «Formalism».«MainNotions».«flipOneThree».«Pf».«lamAt_add'» := P2M_Formalism_MainNotions_flipOneThree_Pf_lamAt_add__478ce5d43621

-- Prove2me | Theorems.hex_4a.hex_a4.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_lamAt_sub__a0a68a214cb3
-- name    : P2M_Formalism_MainNotions_flipOneThree_Pf_lamAt_sub__a0a68a214cb3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:04:01.879982+00:00
-- url     : https://prove2.me/theorems/4aa49fa8-6f9f-5987-8308-af14380cbbc2
-- title:
--   P2 M Formalism Main Notions flip One Three Pf lam At sub  a0a68a214cb3: P2 M Formalism Main Notions flip One Three Pf lam At sub  a0a68a214cb3
-- statement:
--   The P2 M Formalism Main Notions flip One Three Pf lam At sub  a0a68a214cb3 construction uses the P2 M Formalism Main Notions flip One Three Pf lam At sub  a0a68a214cb3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LastNeZero.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LastNeZero.lean#L24-L31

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

theorem P2M_Formalism_MainNotions_flipOneThree_Pf_lamAt_sub__a0a68a214cb3 {n' m : ℕ} (X Y : Fin n' → Fin (m + 1) → ℤ) (s : Fin n') :
    lamAt (X - Y) s = lamAt X s - lamAt Y s := by sorry

alias «Formalism».«MainNotions».«flipOneThree».«Pf».«lamAt_sub'» := P2M_Formalism_MainNotions_flipOneThree_Pf_lamAt_sub__a0a68a214cb3

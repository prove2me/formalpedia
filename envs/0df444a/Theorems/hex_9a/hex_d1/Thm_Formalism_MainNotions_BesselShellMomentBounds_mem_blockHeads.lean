-- Prove2me | Theorems.hex_9a.hex_d1.Thm_Formalism_MainNotions_BesselShellMomentBounds_mem_blockHeads
-- name    : Formalism.MainNotions.BesselShellMomentBounds.mem_blockHeads
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:01:54.173064+00:00
-- url     : https://prove2.me/theorems/9ad1e06e-35a9-49c2-9ccc-48e01ae4f82b
-- title:
--   Bessel Shell Moment Bounds: mem block Heads
-- statement:
--   The Bessel Shell Moment Bounds construction uses the mem block Heads property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L354-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L354-L365

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.mem_blockHeads {K : Type} [Field K] (bs : List (K × ℕ)) : ∀ (acc : ℕ) (p : ℕ × K),
    p ∈ Formalism.MainNotions.OnePlaceEstimates.blockHeads acc bs → ∃ (a : ℕ) (ha : a < bs.length), p = (acc + pS bs a, (bs[a]).1) := by sorry

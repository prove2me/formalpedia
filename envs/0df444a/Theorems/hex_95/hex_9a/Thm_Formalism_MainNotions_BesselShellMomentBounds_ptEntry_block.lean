-- Prove2me | Theorems.hex_95.hex_9a.Thm_Formalism_MainNotions_BesselShellMomentBounds_ptEntry_block
-- name    : Formalism.MainNotions.BesselShellMomentBounds.ptEntry_block
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:55:57.096218+00:00
-- url     : https://prove2.me/theorems/959a27ae-b214-5cfc-8aa3-dd0253e6cd5c
-- title:
--   Bessel Shell Moment Bounds: pt Entry block
-- statement:
--   The Bessel Shell Moment Bounds construction uses the pt Entry block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L21-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L21-L57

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
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.S.Pv.Frames
variable {K : Type} [Field K]

theorem Formalism.MainNotions.BesselShellMomentBounds.ptEntry_block (bs : List (K × ℕ)) : ∀ (p : ℕ) (hp : p < bs.length) (i j : ℕ),
    pS bs p ≤ i → i < pS bs (p + 1) →
    ptEntry bs i j = if i + j + 1 = pS bs p + pS bs (p + 1) then (bs[p]).1 else 0 := by sorry

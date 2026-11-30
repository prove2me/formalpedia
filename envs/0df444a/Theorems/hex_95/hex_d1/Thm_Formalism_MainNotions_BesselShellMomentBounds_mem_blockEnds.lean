-- Prove2me | Theorems.hex_95.hex_d1.Thm_Formalism_MainNotions_BesselShellMomentBounds_mem_blockEnds
-- name    : Formalism.MainNotions.BesselShellMomentBounds.mem_blockEnds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:57:39.803907+00:00
-- url     : https://prove2.me/theorems/95d11d2c-a4e0-5fd6-974e-7838d32263f6
-- title:
--   Bessel Shell Moment Bounds: mem block Ends
-- statement:
--   The Bessel Shell Moment Bounds construction uses the mem block Ends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L310-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L310-L321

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

theorem Formalism.MainNotions.BesselShellMomentBounds.mem_blockEnds (D : D7) (bs : List (D.host.E × ℕ)) : ∀ (acc l : ℕ), l ∈ blockEnds D acc bs →
    ∃ a, a < bs.length ∧ l = acc + pS bs (a + 1) := by sorry

-- Prove2me | Theorems.hex_98.hex_00.Thm_Formalism_MainNotions_BesselShellMomentBounds_block_end_leading_minors_integral
-- name    : Formalism.MainNotions.BesselShellMomentBounds.block_end_leading_minors_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:54:18.675784+00:00
-- url     : https://prove2.me/theorems/980017de-4f47-560b-b61b-85ab0d7ed73e
-- title:
--   Bessel Shell Moment Bounds: block end leading minors integral
-- statement:
--   The Bessel Shell Moment Bounds construction uses the block end leading minors integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L323-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L323-L336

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

theorem Formalism.MainNotions.BesselShellMomentBounds.block_end_leading_minors_integral (D : D7) (T T' : ℕ) (γ : Point D.host.E (D.R.rS + 1)) (h : IsBPt D T T' γ) :
    ∀ l ∈ blockEnds D 0 γ.1, ∃ hl : l ≤ D.R.rS + 1,
      IsIntegral ℤ (leadMinorK (ptMat γ) l hl) ∧ leadMinorK (ptMat γ) l hl ≠ 0 := by sorry

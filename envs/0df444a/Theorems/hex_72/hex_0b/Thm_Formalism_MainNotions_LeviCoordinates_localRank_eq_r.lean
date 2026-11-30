-- Prove2me | Theorems.hex_72.hex_0b.Thm_Formalism_MainNotions_LeviCoordinates_localRank_eq_r
-- name    : Formalism.MainNotions.LeviCoordinates.localRank_eq_r
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:21:13.011831+00:00
-- url     : https://prove2.me/theorems/720b5745-d90c-56ad-b53d-d4162a27ea4d
-- title:
--   Levi Coordinates: local Rank eq r
-- statement:
--   The Levi Coordinates construction uses the local Rank eq r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ExistsTowerOfLocalSetting.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ExistsTowerOfLocalSetting.lean#L33-L38

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions Formalism.BasicNotions.TH

theorem Formalism.MainNotions.LeviCoordinates.localRank_eq_r (D : D7) : rk48 D.R.k D.R.rS = D.R.r := by sorry

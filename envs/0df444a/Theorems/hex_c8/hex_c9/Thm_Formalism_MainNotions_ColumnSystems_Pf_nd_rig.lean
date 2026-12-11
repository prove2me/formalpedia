-- Prove2me | Theorems.hex_c8.hex_c9.Thm_Formalism_MainNotions_ColumnSystems_Pf_nd_rig
-- name    : Formalism.MainNotions.ColumnSystems.Pf.nd_rig
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T21:43:26.49786+00:00
-- url     : https://prove2.me/theorems/c8c97513-cb4c-5f3e-9531-f70b16921213
-- title:
--   Pf: nd rig
-- statement:
--   The Pf construction uses the nd rig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NdHomSingle.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NdHomSingle.lean#L28-L32

import Definitions.hex_79.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_StdPolyEq
import Definitions.hex_f6.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopOddNeEndAny
import Definitions.hex_92.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProdTensor
import Definitions.hex_7d.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NdHomSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}

theorem Formalism.MainNotions.ColumnSystems.Pf.nd_rig (L : LvDat C0 CE1 CE2 mu X β) (a0 : Fin (numSeg X.TT) → ℕ) (j0 : Fin (numSeg X.TT)) :
    ndM X (rig L a0 j0) = 0 := by sorry

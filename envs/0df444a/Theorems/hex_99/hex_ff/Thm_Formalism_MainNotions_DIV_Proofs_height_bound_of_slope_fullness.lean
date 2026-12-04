-- Prove2me | Theorems.hex_99.hex_ff.Thm_Formalism_MainNotions_DIV_Proofs_height_bound_of_slope_fullness
-- name    : Formalism.MainNotions.DIV.Proofs.height_bound_of_slope_fullness
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:41:00.293631+00:00
-- url     : https://prove2.me/theorems/99fffe18-9450-5de6-9e5f-fe507bf8564d
-- title:
--   Proofs: height bound of slope fullness
-- statement:
--   The Proofs construction uses the height bound of slope fullness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/HeightBoundOfComponentBounds.lean#L45-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/HeightBoundOfComponentBounds.lean#L45-L71

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_69.hex_d6.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_HeightBoundOfComponentBounds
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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Proofs.height_bound_of_slope_fullness {eps : ℝ} (Fm : FamP eps) (CH : ℝ) (h4 : Formalism.MainNotions.LocalQuadraticParts.SlopeLemmaFamily Fm)
    (hrk : Formalism.MainNotions.J.MuRank Fm) (hfull : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, (Fm.D x i).NuFull)
    (hrest : HHRestB Fm CH) : Formalism.MainNotions.LocalQuadraticParts.FrameNumberBoundFamily Fm Fm.Csz CH := by sorry

-- Prove2me | Theorems.hex_a6.hex_b1.Thm_Formalism_MainNotions_GL3r7_DivisionRowsRationalLatticeOnFamily_toEd
-- name    : Formalism.MainNotions.GL3r7.DivisionRowsRationalLatticeOnFamily.toEd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:57:54.543133+00:00
-- url     : https://prove2.me/theorems/a6b10667-b1ff-5e11-95e2-cd2fc56a7236
-- title:
--   Division Rows Rational Lattice On Family: to Ed
-- statement:
--   The Division Rows Rational Lattice On Family construction uses the to Ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StatementTranslationInvariantSeventh.lean#L578-L579
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StatementTranslationInvariantSeventh.lean#L578-L579

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_aa.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FormalGroupJets
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_04.hex_17.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementFamilyConstant
import Definitions.hex_b2.hex_09.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementTranslationInvariantSeventh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3r7
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric

theorem Formalism.MainNotions.GL3r7.DivisionRowsRationalLatticeOnFamily.toEd {eps : ℝ} {Fm : Formalism.MainNotions.FamP eps} (h : DivisionRowsRationalLatticeOnFamily Fm) : TwistedThetaFamilies.TwistedThetaOnFamily Fm (1 / 2) := by sorry

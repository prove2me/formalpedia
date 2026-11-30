-- Prove2me | Theorems.hex_aa.hex_ba.Thm_Formalism_MainNotions_GL3Theta_chiQ_move
-- name    : Formalism.MainNotions.GL3Theta.chiQ_move
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:57:56.589381+00:00
-- url     : https://prove2.me/theorems/aaba051c-27cb-5a44-87cc-86e85888d02f
-- title:
--   GL3 Theta: chi Q move
-- statement:
--   The GL3 Theta construction uses the chi Q move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L683-L688
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L683-L688

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Theta
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric

theorem Formalism.MainNotions.GL3Theta.chiQ_move (D : D7) (idl : D.Dt ⧸ D.UO → IdE D) (h : RelDetPinned D idl) (N : ℕ)
    (L L'' : (letI := D.host.cmStar; SDLat D.host.E N)) (x : D.Dt ⧸ D.UO) (i : ℕ)
    (hi : detId D L.1 L''.1 = idl x ^ (i + 1)) : chiQ D (D.relDet N L L'') = chiQ D x ^ (i + 1) := by sorry

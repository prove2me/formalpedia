-- Prove2me | Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
-- name    : Formalism.MainNotions.GL3Theta.TwistedThetaTheorem.mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:17:22.815317+00:00
-- url     : https://prove2.me/theorems/b7808a76-92d5-4bdd-8010-34f8321102a7
-- title:
--   Twisted Theta Theorem: mono
-- statement:
--   The Twisted Theta Theorem construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L953-L959
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L953-L959

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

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

theorem Formalism.MainNotions.GL3Theta.TwistedThetaTheorem.mono {D : D7} {C : ℝ} {X X' : Ideal (𝓞 D.host.K) → ℂ → FamE D → Prop}
    (hX : ∀ cc δ e, X cc δ e → X' cc δ e) (h : TwistedThetaTheorem D C X) : TwistedThetaTheorem D C X' := by sorry

-- Prove2me | Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
-- name    : Formalism.MainNotions.GL3Theta.TwistedThetaTheorem.rec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:18:25.198672+00:00
-- url     : https://prove2.me/theorems/7f485a5b-71b4-4bb0-9c13-a13aa079b9aa
-- title:
--   Twisted Theta Theorem: rec
-- statement:
--   The Twisted Theta Theorem construction uses the rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L969-L999
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L969-L999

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

theorem Formalism.MainNotions.GL3Theta.TwistedThetaTheorem.rec {D : D7} {C : ℝ} {X : Ideal (𝓞 D.host.K) → ℂ → FamE D → Prop} (h : TwistedThetaTheorem D C X)
    (idl : D.Dt ⧸ D.UO → IdE D) (hi : RelDetPinned D idl) (cc : Ideal (𝓞 D.host.K)) (hcc : IsCurveIdeal D cc) (δ : ℂ)
    (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) :
    ∃ e : FamE D, vec22 D (tor0 D cc δ) e ∧ th22 D (tor0 D cc δ) C e ∧ RelativeDeterminantEquation D (tor0 D cc δ) e ∧
      int22 D (tor0 D cc δ) e ∧ mom22 D cc δ e ∧ LargerSupportMomentCondition D cc δ e ∧ str22 D (tor0 D cc δ) e ∧
      famItems D cc δ e ∧ X cc δ e := by sorry

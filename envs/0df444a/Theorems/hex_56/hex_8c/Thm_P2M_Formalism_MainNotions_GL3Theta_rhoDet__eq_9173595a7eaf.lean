-- Prove2me | Theorems.hex_56.hex_8c.Thm_P2M_Formalism_MainNotions_GL3Theta_rhoDet__eq_9173595a7eaf
-- name    : P2M_Formalism_MainNotions_GL3Theta_rhoDet__eq_9173595a7eaf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:03:05.128817+00:00
-- url     : https://prove2.me/theorems/568ce86c-17ad-557c-9d61-b77de6fd829d
-- title:
--   P2 M Formalism Main Notions GL3 Theta rho Det  eq 9173595a7eaf: P2 M Formalism Main Notions GL3 Theta rho Det  eq 9173595a7eaf
-- statement:
--   The P2 M Formalism Main Notions GL3 Theta rho Det  eq 9173595a7eaf construction uses the P2 M Formalism Main Notions GL3 Theta rho Det  eq 9173595a7eaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L493-L495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L493-L495

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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

theorem P2M_Formalism_MainNotions_GL3Theta_rhoDet__eq_9173595a7eaf (D : D7) (u : D.what₂.Word) (i : ℕ) (c : (D.mem u).C.cls (i + 1)) :
    (D.mem u).C.rhoDet' i c = ((rhoCh' D i (D.detCls u (i + 1) c) : ℂˣ) : ℂ) := by sorry

alias «Formalism».«MainNotions».«GL3Theta».«rhoDet'_eq» := P2M_Formalism_MainNotions_GL3Theta_rhoDet__eq_9173595a7eaf

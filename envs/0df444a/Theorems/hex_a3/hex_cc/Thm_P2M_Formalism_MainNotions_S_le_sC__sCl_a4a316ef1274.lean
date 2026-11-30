-- Prove2me | Theorems.hex_a3.hex_cc.Thm_P2M_Formalism_MainNotions_S_le_sC__sCl_a4a316ef1274
-- name    : P2M_Formalism_MainNotions_S_le_sC__sCl_a4a316ef1274
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:27:22.160884+00:00
-- url     : https://prove2.me/theorems/a3cc4d19-b757-4a87-b757-31cadb0adc99
-- title:
--   P2 M Formalism Main Notions S le s C  s Cl a4a316ef1274: P2 M Formalism Main Notions S le s C  s Cl a4a316ef1274
-- statement:
--   The P2 M Formalism Main Notions S le s C  s Cl a4a316ef1274 construction uses the P2 M Formalism Main Notions S le s C  s Cl a4a316ef1274 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LeSCSCl.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LeSCSCl.lean#L56-L61

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.MainNotions
variable {eps : ℝ}

theorem P2M_Formalism_MainNotions_S_le_sC__sCl_a4a316ef1274 {Fm : FamP eps} {K : TransportedAlt} {CH : ℝ} (h : Fm.Large K CH) :
    K.last (Fm.cOut ++ Fm.cMid CH) ≤ sC' Fm ∧ K.last (Fm.cOut ++ Fm.cMid CH) ≤ sCl Fm := by sorry

alias «Formalism».«MainNotions».«S».«le_sC'_sCl» := P2M_Formalism_MainNotions_S_le_sC__sCl_a4a316ef1274

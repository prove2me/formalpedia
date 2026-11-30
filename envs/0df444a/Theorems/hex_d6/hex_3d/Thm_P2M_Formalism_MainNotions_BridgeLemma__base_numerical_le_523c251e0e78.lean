-- Prove2me | Theorems.hex_d6.hex_3d.Thm_P2M_Formalism_MainNotions_BridgeLemma__base_numerical_le_523c251e0e78
-- name    : P2M_Formalism_MainNotions_BridgeLemma__base_numerical_le_523c251e0e78
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:01:04.357277+00:00
-- url     : https://prove2.me/theorems/d63da7ea-256b-5dd3-9e32-e06747ed1acd
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  base numerical le 523c251e0e78: P2 M Formalism Main Notions Bridge Lemma  base numerical le 523c251e0e78
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  base numerical le 523c251e0e78 construction uses the P2 M Formalism Main Notions Bridge Lemma  base numerical le 523c251e0e78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L213-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L213-L224

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__base_numerical_le_523c251e0e78 (k s b B : ℝ) (hb2 : 2 ≤ b) (hk0 : 0 ≤ k) (hkB : k ≤ B) (hs0 : 0 ≤ s) (hs : s ≤ b) :
    2 * k * s * 2 * 9 ≤ b ^ 7 * B := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«base_numerical_le» := P2M_Formalism_MainNotions_BridgeLemma__base_numerical_le_523c251e0e78

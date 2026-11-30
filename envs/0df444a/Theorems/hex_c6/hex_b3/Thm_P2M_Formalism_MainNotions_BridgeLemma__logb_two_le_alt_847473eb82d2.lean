-- Prove2me | Theorems.hex_c6.hex_b3.Thm_P2M_Formalism_MainNotions_BridgeLemma__logb_two_le_alt_847473eb82d2
-- name    : P2M_Formalism_MainNotions_BridgeLemma__logb_two_le_alt_847473eb82d2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:11:49.354132+00:00
-- url     : https://prove2.me/theorems/c6b3daf6-47e8-42e1-82e3-2c9cff065990
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  logb two le alt 847473eb82d2: P2 M Formalism Main Notions Bridge Lemma  logb two le alt 847473eb82d2
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  logb two le alt 847473eb82d2 construction uses the P2 M Formalism Main Notions Bridge Lemma  logb two le alt 847473eb82d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L198-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L198-L203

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

theorem P2M_Formalism_MainNotions_BridgeLemma__logb_two_le_alt_847473eb82d2 (x : ℝ) (hx : 1 ≤ x) : 0 ≤ Real.logb 2 x ∧ Real.logb 2 x ≤ 3 / 2 * Real.log x := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«logb_two_le_alt» := P2M_Formalism_MainNotions_BridgeLemma__logb_two_le_alt_847473eb82d2

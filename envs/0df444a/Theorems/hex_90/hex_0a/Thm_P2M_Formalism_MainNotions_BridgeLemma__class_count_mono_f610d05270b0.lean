-- Prove2me | Theorems.hex_90.hex_0a.Thm_P2M_Formalism_MainNotions_BridgeLemma__class_count_mono_f610d05270b0
-- name    : P2M_Formalism_MainNotions_BridgeLemma__class_count_mono_f610d05270b0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:58:42.930534+00:00
-- url     : https://prove2.me/theorems/900a8c21-4aee-5c53-bd13-b1a14a95eee2
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  class count mono f610d05270b0: P2 M Formalism Main Notions Bridge Lemma  class count mono f610d05270b0
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  class count mono f610d05270b0 construction uses the P2 M Formalism Main Notions Bridge Lemma  class count mono f610d05270b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L15-L26

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__class_count_mono_f610d05270b0 {α : Type} {X Y : Set α} (R : α → α → Prop) (h : X ⊆ Y) : cntCl X R ≤ cntCl Y R := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«class_count_mono» := P2M_Formalism_MainNotions_BridgeLemma__class_count_mono_f610d05270b0

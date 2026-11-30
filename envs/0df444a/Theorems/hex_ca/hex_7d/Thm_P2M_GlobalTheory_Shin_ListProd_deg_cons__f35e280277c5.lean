-- Prove2me | Theorems.hex_ca.hex_7d.Thm_P2M_GlobalTheory_Shin_ListProd_deg_cons__f35e280277c5
-- name    : P2M_GlobalTheory_Shin_ListProd_deg_cons__f35e280277c5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:04:29.292811+00:00
-- url     : https://prove2.me/theorems/ca7debd6-e9e1-4a23-9a15-dcd64e310209
-- title:
--   P2 M Global Theory Shin List Prod deg cons  f35e280277c5: P2 M Global Theory Shin List Prod deg cons  f35e280277c5
-- statement:
--   The P2 M Global Theory Shin List Prod deg cons  f35e280277c5 construction uses the P2 M Global Theory Shin List Prod deg cons  f35e280277c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraProductCuspidalGLListProperties.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraProductCuspidalGLListProperties.lean#L15-L16

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_5a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssocStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_fc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLCommStatement
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLOneLeftRightUnitStatement
import Definitions.hex_8c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductCuspidalGLListProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.ListProd
variable {F : Type} [Field F]

theorem P2M_GlobalTheory_Shin_ListProd_deg_cons__f35e280277c5 (p : ℕ × ℕ) (L : List (ℕ × ℕ)) : deg (p :: L) = p.1 + deg L := by sorry

alias «GlobalTheory».«Shin».«ListProd».«deg_cons'» := P2M_GlobalTheory_Shin_ListProd_deg_cons__f35e280277c5

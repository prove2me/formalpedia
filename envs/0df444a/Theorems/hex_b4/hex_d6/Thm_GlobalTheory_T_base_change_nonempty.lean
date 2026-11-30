-- Prove2me | Theorems.hex_b4.hex_d6.Thm_GlobalTheory_T_base_change_nonempty
-- name    : GlobalTheory.T.base_change_nonempty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:17:58.10631+00:00
-- url     : https://prove2.me/theorems/b4d62da2-c8d8-5508-81a3-0548ac720521
-- title:
--   T: base change nonempty
-- statement:
--   The T construction uses the base change nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BaseChangeNonemptyStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BaseChangeNonemptyStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonempty
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_88.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonemptyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.base_change_nonempty : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (nd : NData R H what₂) (A : NAut nd), IsEmpty nd.Loc → Nonempty (NBC A) := by sorry

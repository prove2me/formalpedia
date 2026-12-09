-- Prove2me | Theorems.hex_ae.hex_34.Thm_Formalism_L2_Col_inLevelZero_iff_unitriangular
-- name    : Formalism.L2.Col.inLevelZero_iff_unitriangular
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T17:58:18.472405+00:00
-- url     : https://prove2.me/theorems/ae3455b9-c901-5bb8-b584-f632d5a13da8
-- title:
--   Col: in Level Zero iff unitriangular
-- statement:
--   The Col construction uses the in Level Zero iff unitriangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedHIw.lean#L50-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedHIw.lean#L50-L68

import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere
import Definitions.hex_0c.hex_3e.Def_Formalism_LocalToGlobal_Columns_TiedGlRec
import Definitions.hex_b1.hex_15.Def_Formalism_LocalToGlobal_Columns_TiedHIw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
open Formalism.L2.Forms (kv redM InJ aOf fcOf)
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Col.inLevelZero_iff_unitriangular (R : Ranks) {κ : Type} [Field κ] (M : Matrix (Fin (R.N 0)) (Fin (R.N 0)) κ) :
    InJ (aOf R 0) R.t (fcOf R 0) (decide (0 = R.m)) M ↔ ∀ p q : Fin (R.N 0), (q < p → M p q = 0) ∧ M p p = 1 := by sorry

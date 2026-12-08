-- Prove2me | Theorems.hex_8a.hex_38.Thm_Formalism_L2_Col_GSD_Dua_jOf_smul
-- name    : Formalism.L2.Col.GSD.Dua.jOf_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:14:49.12595+00:00
-- url     : https://prove2.me/theorems/8a3807fe-b51d-54d5-9584-7cbb09e1d501
-- title:
--   Dua: j Of smul
-- statement:
--   The Dua construction uses the j Of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L168-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L168-L170

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_b3.hex_4e.Def_Formalism_LocalToGlobal_Columns_RecordInst
import Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GSD.Dua
variable {S S' : GSD K} (P : Dua S S') (σ : K →+* ℂ)
variable {σ} (E : S.Ev σ) {ι : Type} [Fintype ι]

theorem Formalism.L2.Col.GSD.Dua.jOf_smul (b : ι → S'.EqFun) (t : ℂ) (z : ι → ℂ) : P.jOf E b (t • z) = starRingEnd ℂ t • P.jOf E b z := by sorry

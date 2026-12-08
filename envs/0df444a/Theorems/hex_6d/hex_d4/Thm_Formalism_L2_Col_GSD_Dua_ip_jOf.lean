-- Prove2me | Theorems.hex_6d.hex_d4.Thm_Formalism_L2_Col_GSD_Dua_ip_jOf
-- name    : Formalism.L2.Col.GSD.Dua.ip_jOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:15:38.724521+00:00
-- url     : https://prove2.me/theorems/6dd4075f-0d19-5339-a6fa-fce6d82998bf
-- title:
--   Dua: ip j Of
-- statement:
--   The Dua construction uses the ip j Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L127-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L127-L131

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

theorem Formalism.L2.Col.GSD.Dua.ip_jOf (hG : IsUnit E.gram.det) (b : ι → S'.EqFun) (z : ι → ℂ) (c : S.Cl) (x : S.V) :
    E.ip (P.jOf E b z c) (E.ev x) = ∑ a, z a * σ (P.B x ((b a : S'.D → S'.V) (P.eD (S.outSec.rep c)))) := by sorry

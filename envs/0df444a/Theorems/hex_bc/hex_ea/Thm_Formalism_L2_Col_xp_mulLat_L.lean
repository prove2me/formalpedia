-- Prove2me | Theorems.hex_bc.hex_ea.Thm_Formalism_L2_Col_xp_mulLat_L
-- name    : Formalism.L2.Col.xp_mulLat_L
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T20:41:49.136786+00:00
-- url     : https://prove2.me/theorems/bcead9f8-cbab-5321-84e6-6dc7ca4324c1
-- title:
--   Col: xp mul Lat L
-- statement:
--   The Col construction uses the xp mul Lat L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpT.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpT.lean#L20-L31

import Definitions.hex_a4.hex_bd.Def_Formalism_LocalToGlobal_Columns_TiedXpV
import Definitions.hex_72.hex_53.Def_Formalism_LocalToGlobal_Columns_TiedAtT
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_8b.hex_3b.Def_Formalism_LocalToGlobal_Columns_TiedXpT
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.Col.xp_mulLat_L (hc : CMData F E) {n : ℕ} [NeZero n] {ST SG : Finset (Pl E)} {H : Subgroup (GLG E n SG)} (g : UF E n × H)
    (e : DecoSet E n ST SG) :
    Formalism.L2.Forms.mulLat (((ratEquiv hc n).symm g.1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) e.1.L = (g • e).1.L := by sorry

-- Prove2me | Theorems.hex_7e.hex_d8.Thm_Formalism_L2_Col_tilBaseFv
-- name    : Formalism.L2.Col.tilBaseFv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T13:02:53.794485+00:00
-- url     : https://prove2.me/theorems/7ed8af51-d20d-5af6-80ca-98eb41193db7
-- title:
--   Col: til Base Fv
-- statement:
--   The Col construction uses the til Base Fv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpB.lean#L113-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpB.lean#L113-L118

import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Definitions.hex_84.hex_ab.Def_Formalism_LocalToGlobal_Columns_TiedXpB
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
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d) (hQ : PtSurj d)
set_option maxHeartbeats 1000000

theorem Formalism.L2.Col.tilBaseFv (u : d.what₂.Word) :
    CF.TilBaseFv (tildeLatticeAgreement a hS hH hP u) (classAgreement a hS hH hQ u d.R.m le_rfl) (formModuleEquivAtPlace a hS hH hQ u d.R.m le_rfl) := by sorry

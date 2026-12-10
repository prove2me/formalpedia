-- Prove2me | Theorems.hex_d1.hex_12.Thm_Formalism_L2_Col_stepUpNatTied
-- name    : Formalism.L2.Col.stepUpNatTied
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T04:50:04.972292+00:00
-- url     : https://prove2.me/theorems/d112d03f-8afb-58bc-9160-e4bd76ce8060
-- title:
--   Col: step Up Nat Tied
-- statement:
--   The Col construction uses the step Up Nat Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnRec.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnRec.lean#L32-L33

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_27.hex_30.Def_Formalism_LocalToGlobal_Columns_TiedValAll
import Definitions.hex_57.hex_61.Def_Formalism_LocalToGlobal_Columns_TiedUpDnRec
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (u : d.what₂.Word) (i : ℕ)
  (hi : i ≤ d.R.m)

theorem Formalism.L2.Col.stepUpNatTied : CF.UpNatTie (levelAgreement a hS hH u i hi) (classAgreement a hS hH hP u i hi) (valuationAgreementConcrete a hS hH hP u i hi) := by sorry

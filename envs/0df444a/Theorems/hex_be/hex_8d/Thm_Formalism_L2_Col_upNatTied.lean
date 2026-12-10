-- Prove2me | Theorems.hex_be.hex_8d.Thm_Formalism_L2_Col_upNatTied
-- name    : Formalism.L2.Col.upNatTied
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T04:53:25.903231+00:00
-- url     : https://prove2.me/theorems/be8d872c-829b-59dd-b42a-cceb1c8a3d5c
-- title:
--   Col: up Nat Tied
-- statement:
--   The Col construction uses the up Nat Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnRec.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnRec.lean#L20-L23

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
set_option maxHeartbeats 1000000

theorem Formalism.L2.Col.upNatTied (W : CF.ValTied (D := d.colRec a) u (atTTied a hH u).eV i hi (classAgreement a hS hH hP u i hi))
    (hW : ∀ s, (W.eY s).1 = s.1) : CF.UpNatTie (levelAgreement a hS hH u i hi) (classAgreement a hS hH hP u i hi) W := by sorry

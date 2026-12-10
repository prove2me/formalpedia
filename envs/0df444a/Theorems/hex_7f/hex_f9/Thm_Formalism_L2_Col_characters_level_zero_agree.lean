-- Prove2me | Theorems.hex_7f.hex_f9.Thm_Formalism_L2_Col_characters_level_zero_agree
-- name    : Formalism.L2.Col.characters_level_zero_agree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T06:10:34.882412+00:00
-- url     : https://prove2.me/theorems/7ff91d08-5ef8-50c5-af23-341a4ada7582
-- title:
--   Col: characters level zero agree
-- statement:
--   The Col construction uses the characters level zero agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CharactersLevelZeroAgree.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CharactersLevelZeroAgree.lean#L57-L64

import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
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
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (hK : LocalLevelIsKOneEverywhere d)
  (S : GSplit (Pr := d.Pr) d.sp.cm) (hI : IwAll d S)

theorem Formalism.L2.Col.characters_level_zero_agree (u : d.what₂.Word) :
    Formalism.L2.Forms.SameCar (Formalism.L2.Forms.rank_eq_first_level d.R) ((hermCols a hS hP hK S hI).lev0 u).Lb (classAgreement a hS hH hP u 0 (Nat.zero_le _)).lev.Lb
      ((hermCols a hS hP hK S hI).lev0 u).Uloc (classAgreement a hS hH hP u 0 (Nat.zero_le _)).lev.Uloc
      ((hermCols a hS hP hK S hI).lev0 u).U (classAgreement a hS hH hP u 0 (Nat.zero_le _)).lev.U
      (fun c => (((hermCols a hS hP hK S hI).lev0 u).y c).1) (fun c => ((classAgreement a hS hH hP u 0 (Nat.zero_le _)).y c).1)
      (fun c t => (((hermCols a hS hP hK S hI).lev0 u).stabI c t).1)
      (fun c t => ((classAgreement a hS hH hP u 0 (Nat.zero_le _)).stabI c t).1) := by sorry

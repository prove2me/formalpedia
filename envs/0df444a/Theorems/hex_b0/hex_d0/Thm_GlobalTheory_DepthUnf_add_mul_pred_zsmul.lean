-- Prove2me | Theorems.hex_b0.hex_d0.Thm_GlobalTheory_DepthUnf_add_mul_pred_zsmul
-- name    : GlobalTheory.DepthUnf.add_mul_pred_zsmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:29:31.623782+00:00
-- url     : https://prove2.me/theorems/b0d024fe-2123-5e8e-a4ad-3b82d69b2acd
-- title:
--   Depth Unf: add mul pred zsmul
-- statement:
--   The Depth Unf construction uses the add mul pred zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatProductDepthPeriodicGcd.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatProductDepthPeriodicGcd.lean#L25-L27

import Mathlib
import Definitions.hex_02.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExpansionIff
import Definitions.hex_2b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatProductDepthPeriodicGcd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.DepthUnf GlobalTheory.SumSize GlobalTheory.RowClaim
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DepthUnf
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}

theorem GlobalTheory.DepthUnf.add_mul_pred_zsmul {A : Type*} [AddCommGroup A] (k : ℕ) (n : ℤ) (z w : A) :
    (z + ((k : ℤ) * (n - 1)) • w) + k • w = z + ((k : ℤ) * n) • w := by sorry

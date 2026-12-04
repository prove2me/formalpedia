-- Prove2me | Theorems.hex_8d.hex_d7.Thm_GlobalTheory_T_absNorm_gridModulus_le_exp_depthLogNormSum
-- name    : GlobalTheory.T.absNorm_gridModulus_le_exp_depthLogNormSum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:46:57.177054+00:00
-- url     : https://prove2.me/theorems/8dd7a171-a785-5436-9eb1-450fc54049aa
-- title:
--   T: abs Norm grid Modulus le exp depth Log Norm Sum
-- statement:
--   The T construction uses the abs Norm grid Modulus le exp depth Log Norm Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormGridModulusLeExpDepthLogNormSumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormGridModulusLeExpDepthLogNormSumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormGridModulusLeExpDepthLogNormSum
import Definitions.hex_43.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HBdNonneg
import Definitions.hex_47.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormGridModulusLeExpDepthLogNormSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ClassCount
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.absNorm_gridModulus_le_exp_depthLogNormSum : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc), D.host.F = maximalRealSubfield D.host.E → (Ideal.absNorm G.modul : ℝ) ≤ Real.exp (2 * sig G) := by sorry

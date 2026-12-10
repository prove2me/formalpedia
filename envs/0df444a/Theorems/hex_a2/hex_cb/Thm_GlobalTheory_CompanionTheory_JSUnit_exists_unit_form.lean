-- Prove2me | Theorems.hex_a2.hex_cb.Thm_GlobalTheory_CompanionTheory_JSUnit_exists_unit_form
-- name    : GlobalTheory.CompanionTheory.JSUnit.exists_unit_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:29:20.568574+00:00
-- url     : https://prove2.me/theorems/a2cb5d2c-9adb-56a9-b651-873e85a4a390
-- title:
--   JSUnit: exists unit form
-- statement:
--   The JSUnit construction uses the exists unit form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitForm.lean#L55-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitForm.lean#L55-L85

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_d9.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalEqTwistNormalised
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantHermitianFormCuspidalRep
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_d3.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitForm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.LFun PositivityTheory.JacquetShalikaLocal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSUnit
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.JSUnit.exists_unit_form : G1 := by sorry

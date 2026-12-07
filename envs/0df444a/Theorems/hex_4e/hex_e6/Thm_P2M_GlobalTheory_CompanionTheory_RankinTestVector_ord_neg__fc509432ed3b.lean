-- Prove2me | Theorems.hex_4e.hex_e6.Thm_P2M_GlobalTheory_CompanionTheory_RankinTestVector_ord_neg__fc509432ed3b
-- name    : P2M_GlobalTheory_CompanionTheory_RankinTestVector_ord_neg__fc509432ed3b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:12.526335+00:00
-- url     : https://prove2.me/theorems/4ee634ff-bc07-5b33-8d27-fff25110cc38
-- title:
--   P2 M Global Theory Companion Theory Rankin Test Vector ord neg  fc509432ed3b: P2 M Global Theory Companion Theory Rankin Test Vector ord neg  fc509432ed3b
-- statement:
--   The P2 M Global Theory Companion Theory Rankin Test Vector ord neg  fc509432ed3b construction uses the P2 M Global Theory Companion Theory Rankin Test Vector ord neg  fc509432ed3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L535-L543
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L535-L543

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem P2M_GlobalTheory_CompanionTheory_RankinTestVector_ord_neg__fc509432ed3b {x : F} (hx : x ≠ 0) : ord (-x) = ord x := by sorry

alias «GlobalTheory».«CompanionTheory».«RankinTestVector».«ord_neg'» := P2M_GlobalTheory_CompanionTheory_RankinTestVector_ord_neg__fc509432ed3b

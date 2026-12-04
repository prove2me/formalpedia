-- Prove2me | Theorems.hex_90.hex_49.Thm_P2M_GlobalTheory_CompanionTheory_RealCountG_ExtMulti_single_neg__31ed382b3b96
-- name    : P2M_GlobalTheory_CompanionTheory_RealCountG_ExtMulti_single_neg__31ed382b3b96
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:25:38.708816+00:00
-- url     : https://prove2.me/theorems/904958fb-4e8d-5d80-a6ee-df6c87baf0c2
-- title:
--   P2 M Global Theory Companion Theory Real Count G Ext Multi single neg  31ed382b3b96: P2 M Global Theory Companion Theory Real Count G Ext Multi single neg  31ed382b3b96
-- statement:
--   The P2 M Global Theory Companion Theory Real Count G Ext Multi single neg  31ed382b3b96 construction uses the P2 M Global Theory Companion Theory Real Count G Ext Multi single neg  31ed382b3b96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsInvariantExtending.lean#L171-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsInvariantExtending.lean#L171-L175

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_21.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModelStatement
import Definitions.hex_84.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieActionStatement
import Definitions.hex_48.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightTensorDecompositionStatement
import Definitions.hex_ab.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeUnitaryActionStatement
import Definitions.hex_7b.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvariantExtending
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.ExtMulti
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_GlobalTheory_CompanionTheory_RealCountG_ExtMulti_single_neg__31ed382b3b96 (a b : Fin n) (c : ℂ) :
    (Matrix.single a b (-c) : Matrix (Fin n) (Fin n) ℂ) = -Matrix.single a b c := by sorry

alias «GlobalTheory».«CompanionTheory».«RealCountG».«ExtMulti».«single_neg'» := P2M_GlobalTheory_CompanionTheory_RealCountG_ExtMulti_single_neg__31ed382b3b96

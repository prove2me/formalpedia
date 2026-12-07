-- Prove2me | Theorems.hex_49.hex_06.Thm_P2M_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Supp_modulus_add_le__8404c4a0e0be
-- name    : P2M_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Supp_modulus_add_le__8404c4a0e0be
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:49:49.977485+00:00
-- url     : https://prove2.me/theorems/4906bc47-0567-5c79-84cb-cbf8f2f0d049
-- title:
--   P2 M Global Theory Companion Theory GL2 Dual Whittaker Pair Supp modulus add le  8404c4a0e0be: P2 M Global Theory Companion Theory GL2 Dual Whittaker Pair Supp modulus add le  8404c4a0e0be
-- statement:
--   The P2 M Global Theory Companion Theory GL2 Dual Whittaker Pair Supp modulus add le  8404c4a0e0be construction uses the P2 M Global Theory Companion Theory GL2 Dual Whittaker Pair Supp modulus add le  8404c4a0e0be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierSupportBounded.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierSupportBounded.lean#L16-L33

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_c9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialFourierInversion
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierSupportBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem P2M_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Supp_modulus_add_le__8404c4a0e0be (x y : F) : (modulus (x + y) : ℝ) ≤ modulus x + modulus y := by sorry

alias «GlobalTheory».«CompanionTheory».«GL2DualWhittakerPair».«Supp».«modulus_add_le'» := P2M_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Supp_modulus_add_le__8404c4a0e0be

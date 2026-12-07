-- Prove2me | Theorems.hex_74.hex_20.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Supp_continuous_concatenate_single_entry
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.continuous_concatenate_single_entry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:49:16.722011+00:00
-- url     : https://prove2.me/theorems/7420208b-8ae8-5242-bfc8-8da5aefb7a8b
-- title:
--   Supp: continuous concatenate single entry
-- statement:
--   The Supp construction uses the continuous concatenate single entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierSupportBounded.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierSupportBounded.lean#L76-L80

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

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.continuous_concatenate_single_entry (i j : Fin 2) :
    Continuous fun t : F => cat3 (Matrix.single i j t) (0 : Fin 2 → F) := by sorry

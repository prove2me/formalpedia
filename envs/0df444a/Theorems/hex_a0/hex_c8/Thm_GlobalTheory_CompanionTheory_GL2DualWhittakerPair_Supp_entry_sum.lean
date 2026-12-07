-- Prove2me | Theorems.hex_a0.hex_c8.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Supp_entry_sum
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.entry_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:49:22.167174+00:00
-- url     : https://prove2.me/theorems/a0c8ae8f-3ef5-56c8-8a1f-7f938ca8aa50
-- title:
--   Supp: entry sum
-- statement:
--   The Supp construction uses the entry sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierSupportBounded.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierSupportBounded.lean#L82-L85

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

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.entry_sum (Z A : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) (t : F) :
    (Z * Matrix.single i j t * A) 0 1 + (Z * Matrix.single i j t * A) 1 0 =
      t * (Z 0 i * A j 1 + Z 1 i * A j 0) := by sorry

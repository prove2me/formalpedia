-- Prove2me | Theorems.hex_89.hex_dd.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypUnit_hform_conj
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypUnit.hform_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:19:01.233786+00:00
-- url     : https://prove2.me/theorems/89dd0311-d2a0-5bf2-8699-2d9a17984787
-- title:
--   Hyp Unit: hform conj
-- statement:
--   The Hyp Unit construction uses the hform conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMovingUnitVector.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMovingUnitVector.lean#L49-L53

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_75.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMovingUnitVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypUnit
variable {K : Type} [CommRing K] {M : ℕ}
variable (s : K →+* K) (A : Matrix (Fin M) (Fin M) K)

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypUnit.hform_conj (hs : ∀ e, s (s e) = e) (hA : ∀ i j, s (A j i) = A i j) (x y : Fin M → K) :
    s (hform s A x y) = hform s A y x := by sorry

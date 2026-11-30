-- Prove2me | Theorems.hex_da.hex_e5.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_qr_unitary
-- name    : GlobalTheory.CompanionTheory.SaGen.PairList.qr_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:18:16.74351+00:00
-- url     : https://prove2.me/theorems/dae5bacf-b7b6-5a1e-ab3e-6ab9a323b033
-- title:
--   Pair List: qr unitary
-- statement:
--   The Pair List construction uses the qr unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionsGenerateSubgroup.lean#L102-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionsGenerateSubgroup.lean#L102-L128

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_ce.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionsGenerateSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.PairList
open Matrix
variable {R : Type} [CommRing R] {M : ℕ}

theorem GlobalTheory.CompanionTheory.SaGen.PairList.qr_unitary (c : R →+* R) (hc : ∀ x, c (c x) = x) (Jm : Matrix (Fin M) (Fin M) R)
    (hJ : ∀ i j, c (Jm j i) = Jm i j) (a : Fin M → R) (k : R)
    (hk : k + c k + c k * k * Formalism.UG.hform c Jm a a = 0) :
    Formalism.UG.cT c (qr c Jm a k) * Jm * qr c Jm a k = Jm := by sorry

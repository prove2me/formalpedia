-- Prove2me | Theorems.hex_55.hex_2f.Thm_GlobalTheory_CompanionTheory_SaGen_LiftSupp_mul_det_eq_of_mul_entries
-- name    : GlobalTheory.CompanionTheory.SaGen.LiftSupp.mul_det_eq_of_mul_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:15:58.520401+00:00
-- url     : https://prove2.me/theorems/552f500a-8569-53a6-bd3f-bedb6c0006ed
-- title:
--   Lift Supp: mul det eq of mul entries
-- statement:
--   The Lift Supp construction uses the mul det eq of mul entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLiftSpecialSupport.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLiftSpecialSupport.lean#L16-L32

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_2e.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLiftSpecialSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.LiftSupp
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CompanionTheory.SaGen.LiftSupp.mul_det_eq_of_mul_entries (d : R) {A B : Matrix n n R} (h : ∀ i j, d * A i j = d * B i j) :
    d * A.det = d * B.det := by sorry

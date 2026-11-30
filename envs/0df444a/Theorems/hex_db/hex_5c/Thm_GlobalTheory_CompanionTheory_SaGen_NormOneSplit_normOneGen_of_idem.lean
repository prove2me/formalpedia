-- Prove2me | Theorems.hex_db.hex_5c.Thm_GlobalTheory_CompanionTheory_SaGen_NormOneSplit_normOneGen_of_idem
-- name    : GlobalTheory.CompanionTheory.SaGen.NormOneSplit.normOneGen_of_idem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:16:24.319893+00:00
-- url     : https://prove2.me/theorems/db5c3bdc-c565-5083-9ded-ce81fb645938
-- title:
--   Norm One Split: norm One Gen of idem
-- statement:
--   The Norm One Split construction uses the norm One Gen of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormOneGeneratedOfSplitIdempotent.lean#L73-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormOneGeneratedOfSplitIdempotent.lean#L73-L148

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_c5.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfSplitIdempotent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NormOneSplit
variable {K R : Type} [Field K] [CharZero K] [CommRing R] [Nontrivial R] [Algebra K R]

theorem GlobalTheory.CompanionTheory.SaGen.NormOneSplit.normOneGen_of_idem (c : R →+* R) (hK : ∀ a : K, c (algebraMap K R a) = algebraMap K R a)
    (e : R) (he : e * e = e) (hs : e + c e = 1) (hz : e * c e = 0)
    (hsp : ∀ r : R, ∃ a b : K, r = algebraMap K R a * e + algebraMap K R b * c e) :
    NormOneGen c := by sorry

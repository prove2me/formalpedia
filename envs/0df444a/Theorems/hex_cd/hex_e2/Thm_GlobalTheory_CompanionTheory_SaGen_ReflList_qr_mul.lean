-- Prove2me | Theorems.hex_cd.hex_e2.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_qr_mul
-- name    : GlobalTheory.CompanionTheory.SaGen.ReflList.qr_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:19:13.706456+00:00
-- url     : https://prove2.me/theorems/cde2bb41-1ff2-5f76-806a-e90f32f8c5c8
-- title:
--   Refl List: qr mul
-- statement:
--   The Refl List construction uses the qr mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryProductReflections.lean#L85-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryProductReflections.lean#L85-L96

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_5d.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflections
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
open scoped TensorProduct Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.ReflList
open Formalism.UG (hform UJ cT)
variable {R : Type} [CommRing R] {M : ℕ} (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R)

theorem GlobalTheory.CompanionTheory.SaGen.ReflList.qr_mul (a : Fin M → R) (k k' : R) :
    qr c Jm a k * qr c Jm a k' = qr c Jm a (k + k' + k * k' * hform c Jm a a) := by sorry

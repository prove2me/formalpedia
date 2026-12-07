-- Prove2me | Theorems.hex_53.hex_f3.Thm_GlobalTheory_FrobRoots_root_step
-- name    : GlobalTheory.FrobRoots.root_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:39.031989+00:00
-- url     : https://prove2.me/theorems/53f30614-82ca-52bb-bd6f-2bbe5e5f4924
-- title:
--   Frob Roots: root step
-- statement:
--   The Frob Roots construction uses the root step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaOfTiltCompatibleSequence.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaOfTiltCompatibleSequence.lean#L18-L28

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_07.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfTiltCompatibleSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.FrobRoots
open Ideal

theorem GlobalTheory.FrobRoots.root_step {A : Type} [CommRing A] (φ : A →+* A) (hφ : Function.Injective φ) (c : A) (hc : φ c = c) (q : ℕ)
    (ω : ℕ → A) (hω : ∀ n, φ (ω (n + 1)) = ω n) (h0 : φ (ω 0) = c * ω 0 + ω 0 ^ q) :
    ∀ n, c * ω (n + 1) + ω (n + 1) ^ q = ω n := by sorry

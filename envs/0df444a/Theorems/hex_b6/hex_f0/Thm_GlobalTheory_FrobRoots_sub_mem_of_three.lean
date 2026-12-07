-- Prove2me | Theorems.hex_b6.hex_f0.Thm_GlobalTheory_FrobRoots_sub_mem_of_three
-- name    : GlobalTheory.FrobRoots.sub_mem_of_three
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:47:30.778832+00:00
-- url     : https://prove2.me/theorems/b6f0d248-4c3d-54df-81e7-b8fe39538dcf
-- title:
--   Frob Roots: sub mem of three
-- statement:
--   The Frob Roots construction uses the sub mem of three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaOfTiltCompatibleSequence.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaOfTiltCompatibleSequence.lean#L41-L44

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

theorem GlobalTheory.FrobRoots.sub_mem_of_three {O : Type} [CommRing O] (I : Ideal O) {u t y v : O} (h1 : u - t ∈ I) (h2 : t - y ∈ I)
    (h3 : y - v ∈ I) : u - v ∈ I := by sorry

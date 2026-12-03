-- Prove2me | Theorems.hex_8f.hex_ea.Thm_GlobalTheory_MemLoc_PdModP_low_mono
-- name    : GlobalTheory.MemLoc.PdModP.low_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:41:07.71603+00:00
-- url     : https://prove2.me/theorems/8fea2fb4-7b8d-57d3-b69a-46abf6386243
-- title:
--   Pd Mod P: low mono
-- statement:
--   The Pd Mod P construction uses the low mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AcrisDivisibleOfKernelPowers.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AcrisDivisibleOfKernelPowers.lean#L21-L22

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_3d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisMembershipSpanIff
import Definitions.hex_e6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfForallXiPowDvd
import Definitions.hex_c8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerThetaLocalizedEqSpanFontaineXiElement
import Definitions.hex_46.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompatibleRootsOfUnityAndTiltPadic
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_e7.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsMore
import Definitions.hex_b9.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisDivisibleOfKernelPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.PdModP
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

theorem GlobalTheory.MemLoc.PdModP.low_mono (γ : ℕ → A) {M N : ℕ} (h : M ≤ N) : low R γ M ≤ low R γ N := by sorry

-- Prove2me | Theorems.hex_96.hex_35.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ScalarCharacterTwist_modOne_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist.modOne_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:09:59.475623+00:00
-- url     : https://prove2.me/theorems/96351845-96cb-5642-93f4-2ca7efa90dfe
-- title:
--   Scalar Character Twist: mod One iff
-- statement:
--   The Scalar Character Twist construction uses the mod One iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/ScalarCharacterTwist.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/ScalarCharacterTwist.lean#L62-L70

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist
open Formalism.BasicNotions Formalism.MainNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)

theorem GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist.modOne_iff (k : K) : ModOne σ (σ k) ↔ ∀ φ : K →+* ℂ, ‖φ k‖ = 1 := by sorry

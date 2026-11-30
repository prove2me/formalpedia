-- Prove2me | Theorems.hex_b4.hex_c8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PartialLFunctionCharacter_IsFiniteL_unique
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter.IsFiniteL.unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:06:36.609127+00:00
-- url     : https://prove2.me/theorems/b4c88c71-6ae8-5bbe-a51c-ef7bc4ba0e2f
-- title:
--   Is Finite L: unique
-- statement:
--   The Is Finite L construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/PartialLFunctionCharacter.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/PartialLFunctionCharacter.lean#L51-L52

import Mathlib
import Definitions.hex_c0.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NotRootUnity
import Definitions.hex_e2.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PartialLFunctionCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter.IsFiniteL.unique {χ : (AE D)ˣ →* Circle} {Λ Λ' : ℂ → ℂ} (h : IsFiniteL χ Λ) (h' : IsFiniteL χ Λ') : Λ = Λ' := by sorry

-- Prove2me | Theorems.hex_91.hex_0c.Thm_GlobalTheory_HeisDerivFormula_rest_rInt
-- name    : GlobalTheory.HeisDerivFormula.rest_rInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:36:01.788976+00:00
-- url     : https://prove2.me/theorems/910c64cd-8e40-544b-9b3f-0d7b4958bb5b
-- title:
--   Heis Deriv Formula: rest r Int
-- statement:
--   The Heis Deriv Formula construction uses the rest r Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergLineDerivativeEqDirectionalAddPhase.lean#L56-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergLineDerivativeEqDirectionalAddPhase.lean#L56-L70

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ac.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergDerivativeArchimedeanDirectionStatement
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_8b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergLineDerivativeEqDirectionalAddPhase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open scoped Classical
noncomputable section
open IsDedekindDomain
open GlobalTheory GlobalTheory.HeisDerivFormula
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HeisDerivFormula.rest_rInt {κ : Type} [Fintype κ] (g : SInf F κ) :
    Rest (evI F) (g : (κ → mixedEmbedding.mixedSpace F) → ℂ) (rInt F κ) := by sorry

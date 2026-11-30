-- Prove2me | Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
-- name    : GlobalTheory.Mem.Chr.HChar.LevelLe.mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:35:05.558045+00:00
-- url     : https://prove2.me/theorems/6123853e-792f-4499-84fd-c583581d69fb
-- title:
--   Level Le: mul
-- statement:
--   The Level Le construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsUnitaryOfOrder.lean#L343-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsUnitaryOfOrder.lean#L343-L344

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {L : Type} [Field L] [NumberField L] {F : Type} [Field F] [NumberField F] [Algebra F L]
open GlobalTheory.Mem.Chr.HChar

theorem GlobalTheory.Mem.Chr.HChar.LevelLe.mul {χ χ' : HChar L} {v : HeightOneSpectrum (𝓞 L)} {n : ℕ} (h : χ.LevelLe v n) (h' : χ'.LevelLe v n) :
    (χ * χ').LevelLe v n := by sorry

-- Prove2me | Theorems.hex_b7.hex_de.Thm_GlobalTheory_KappaPowMod_algebraicModulusOneAll_pow
-- name    : GlobalTheory.KappaPowMod.algebraicModulusOneAll_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:55:39.839663+00:00
-- url     : https://prove2.me/theorems/b7de56cd-0ef3-57de-912f-a0cc1bdaa5bc
-- title:
--   Kappa Pow Mod: algebraic Modulus One All pow
-- statement:
--   The Kappa Pow Mod construction uses the algebraic Modulus One All pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaProductPowAlgebraicModulusOneAll.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaProductPowAlgebraicModulusOneAll.lean#L30-L33

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_a7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaProductPowAlgebraicModulusOneAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open Classical
noncomputable section
open GlobalTheory GlobalTheory.KappaPowMod

theorem GlobalTheory.KappaPowMod.algebraicModulusOneAll_pow {a : ℂ} (ha : StandardLatticesGL3.Mod1All a) (n : ℕ) : StandardLatticesGL3.Mod1All (a ^ n) := by sorry

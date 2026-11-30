-- Prove2me | Theorems.hex_4a.hex_50.Thm_GlobalTheory_DensityProductCompare_absDiscr_eq
-- name    : GlobalTheory.DensityProductCompare.absDiscr_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:31:05.984053+00:00
-- url     : https://prove2.me/theorems/4a5050be-a065-5fee-9e98-f921c746f376
-- title:
--   Density Product Compare: abs Discr eq
-- statement:
--   The Density Product Compare construction uses the abs Discr eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MultipliableEulerFac.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MultipliableEulerFac.lean#L38-L40

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_93.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultipliableEulerFac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DensityProductCompare
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.DensityProductCompare.absDiscr_eq : IndefiniteRowSideFullHecke.LocalDualIndex.absDiscr F = ((|discr F| : ℤ) : ℝ) := by sorry

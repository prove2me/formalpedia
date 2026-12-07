-- Prove2me | Theorems.hex_70.hex_75.Thm_GlobalTheory_MixPer_JacHom_mul_strictUp_eq_zero
-- name    : GlobalTheory.MixPer.JacHom.mul_strictUp_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:49:41.185783+00:00
-- url     : https://prove2.me/theorems/70750dbf-2a66-5499-a6cd-d9640c89ff3a
-- title:
--   Jac Hom: mul strict Up eq zero
-- statement:
--   The Jac Hom construction uses the mul strict Up eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiActionTargetFlagUnipotentHomEquivariant.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiActionTargetFlagUnipotentHomEquivariant.lean#L14-L29

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.JacHom
variable {D : D7}

theorem GlobalTheory.MixPer.JacHom.mul_strictUp_eq_zero {ρ m : ℕ} {y : Mx D m ρ} (hy : ∀ u ∈ UX D ρ, y ⬝ u.1 = y) {T : Mx D ρ ρ}
    (hT : GlobalTheory.BesselChar.StrictUp T) : y ⬝ T = 0 := by sorry

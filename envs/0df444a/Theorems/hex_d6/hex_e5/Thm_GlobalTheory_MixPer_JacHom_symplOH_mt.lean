-- Prove2me | Theorems.hex_d6.hex_e5.Thm_GlobalTheory_MixPer_JacHom_symplOH_mt
-- name    : GlobalTheory.MixPer.JacHom.symplOH_mt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:49:46.158827+00:00
-- url     : https://prove2.me/theorems/d6e5cb8b-6dca-5c45-ba95-7c55c896b59d
-- title:
--   Jac Hom: sympl OH mt
-- statement:
--   The Jac Hom construction uses the sympl OH mt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiActionTargetFlagUnipotentHomEquivariant.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiActionTargetFlagUnipotentHomEquivariant.lean#L50-L51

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
variable {S T : HSp D}

theorem GlobalTheory.MixPer.JacHom.symplOH_mt (g : GA D T) (x v : WO S T) : symplOH S T (mt T g ⬝ x) (mt T g ⬝ v) = symplOH S T x v := by sorry

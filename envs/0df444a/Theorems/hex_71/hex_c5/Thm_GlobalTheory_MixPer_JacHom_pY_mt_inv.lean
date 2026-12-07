-- Prove2me | Theorems.hex_71.hex_c5.Thm_GlobalTheory_MixPer_JacHom_pY_mt_inv
-- name    : GlobalTheory.MixPer.JacHom.pY_mt_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:50:52.602779+00:00
-- url     : https://prove2.me/theorems/71c56e70-82e7-52f9-9039-dbace11c74f8
-- title:
--   Jac Hom: p Y mt inv
-- statement:
--   The Jac Hom construction uses the p Y mt inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiActionTargetFlagUnipotentHomEquivariant.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiActionTargetFlagUnipotentHomEquivariant.lean#L88-L92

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
variable (ψ : AddChar (AF D.host.F) ℂ) {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D) (y : Mx D S.rank ρ)

theorem GlobalTheory.MixPer.JacHom.pY_mt_inv {n : GA D T} {U : Mx D ρ ρ} (h1 : mt T n ⬝ d.jX = d.jX + d.jX ⬝ U) :
    d.pY ⬝ mt T n⁻¹ = d.pY + adj U ⬝ d.pY := by sorry

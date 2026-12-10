-- Prove2me | Theorems.hex_7c.hex_f8.Thm_GlobalTheory_LevelSeries_PinBase_mulVec_mem_of_basis
-- name    : GlobalTheory.LevelSeries.PinBase.mulVec_mem_of_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T08:46:46.681158+00:00
-- url     : https://prove2.me/theorems/7cf8ab81-8c52-546a-872c-301dcd0953eb
-- title:
--   Pin Base: mul Vec mem of basis
-- statement:
--   The Pin Base construction uses the mul Vec mem of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoreConstantsEqVacuumIdentityUpToPhase.lean#L115-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoreConstantsEqVacuumIdentityUpToPhase.lean#L115-L140

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_b7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGenReadsOfUnitAt
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCcIsEquivAtSerOfOneMapRowOfFive
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalSourceActsOnOrientedThetaBySubstitution
import Definitions.hex_c5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApplyPvNeZero
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ReadsExistsUniqueTheta
import Definitions.hex_34.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoreConstantsEqVacuumIdentityUpToPhase
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.LevelSeries GlobalTheory.LevelSeries.PinBase
variable {D : D7}

theorem GlobalTheory.LevelSeries.PinBase.mulVec_mem_of_basis {n : ℕ} (Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (b : Matrix (Fin n) (Fin n) D.host.E)
    (hb : bᴴ * b = 1) (h : Λ = Formalism.L2.Pj.stdLat D.host.E n)
    (h' : Λ = Submodule.span (𝓞 D.host.E) (Set.range fun a i => b i a)) :
    (∀ x ∈ Λ, b *ᵥ x ∈ Λ) ∧ ∀ x ∈ Λ, bᴴ *ᵥ x ∈ Λ := by sorry

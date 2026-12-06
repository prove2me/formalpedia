-- Prove2me | Theorems.hex_60.hex_83.Thm_GlobalTheory_CuspFrechet_tendsto_apply_of_size
-- name    : GlobalTheory.CuspFrechet.tendsto_apply_of_size
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:19:41.652898+00:00
-- url     : https://prove2.me/theorems/60834726-e3ca-50a8-bf07-ae0530b03823
-- title:
--   Cusp Frechet: tendsto apply of size
-- statement:
--   The Cusp Frechet construction uses the tendsto apply of size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSmoothCuspFormFrechetModerateGrowthRep.lean#L156-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSmoothCuspFormFrechetModerateGrowthRep.lean#L156-L166

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_63.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RWordRTrAdelic
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspFunctionClosedUnderOperations
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
import Definitions.hex_ec.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCompactKinfAndConj
import Definitions.hex_d7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModerateGrowthSobolevSizeRightTranslatePolyBoundStatement
import Definitions.hex_2a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSobolevCauchyTendstoSmoothLimitStatement
import Definitions.hex_06.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCuspFunOfTendstoModerateGrowthSizeStatement
import Definitions.hex_c0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightRealFrameElementLeHsPowStatement
import Definitions.hex_da.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplexDerivativeRightDerivativeCommutatorStatement
import Definitions.hex_8c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoModerateGrowthSizeTranslateNearOneStatement
import Definitions.hex_75.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoModerateGrowthSizeDifferenceQuotientStatement
import Definitions.hex_d7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmoothCuspFormFrechetModerateGrowthRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix Filter
open GlobalTheory.Grow GlobalTheory.Size GlobalTheory.Mem.AutSpace GlobalTheory.Mem.RealTranslate GlobalTheory.PointAtPlaceHom
open scoped ENNReal NNReal Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspFrechet
variable {D : D7} {θ : InfFam D} {V : HSp D} {U : Subgroup (GA D V)} {N : ℕ}
variable {hU : IsOpen (U : Set (GA D V))}

theorem GlobalTheory.CuspFrechet.tendsto_apply_of_size {α : Type} {F : Filter α} {u : α → GA D V → ℂ} {f : GA D V → ℂ}
    (h : Tendsto (fun a => growthSize V N (u a - f)) F (𝓝 0)) (g : GA D V) : Tendsto (fun a => u a g) F (𝓝 (f g)) := by sorry

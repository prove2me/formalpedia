-- Prove2me | Theorems.hex_54.hex_f0.Thm_GlobalTheory_TopZeroFirst_mu_one_unramAt
-- name    : GlobalTheory.TopZeroFirst.mu_one_unramAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:32:55.865935+00:00
-- url     : https://prove2.me/theorems/54f0491e-7b40-5b16-91d2-e0d4522a0476
-- title:
--   Top Zero First: mu one unram At
-- statement:
--   The Top Zero First construction uses the mu one unram At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldingExpansionProductFunctionFixedByKplus.lean#L148-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldingExpansionProductFunctionFixedByKplus.lean#L148-L165

import Mathlib
import Definitions.hex_bb.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColAtFirstPt
import Definitions.hex_2c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProductFunctionTotalTensorInvariantLastArrows
import Definitions.hex_2c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedTensorEigenvalueLaws
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatHatStabOfHatL
import Definitions.hex_6a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridStandardVacuumScalarEqProdLocalPlaces
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumEqProdSplitPlaceFactors
import Definitions.hex_16.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatTensorMoveArgumentsLastRowVertex
import Definitions.hex_a5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepPointMulPeriodUnipotentGLMeasurePreserving
import Definitions.hex_6c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodRowsPrincipalLevelAreRows
import Definitions.hex_cc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemGLintOfEntries
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleLevelFixesVector
import Definitions.hex_8a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIdeleCharEqProdLocOfTameAt
import Definitions.hex_8f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DeterminantIdeleAtSplitPlaceMovedGridNode
import Definitions.hex_a6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StabOfMemCongLev
import Definitions.hex_27.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameReductionEqOneOfCongruentModIdeal
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_32.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevRowSuccInfUA
import Definitions.hex_f0.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingExpansionProductFunctionFixedByKplus
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.TopZeroInv GlobalTheory.TopLevelInv GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.TopZeroFirst
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
open GlobalTheory.RowVacScalar

theorem GlobalTheory.TopZeroFirst.mu_one_unramAt {μ₀ : T} (hL : L.Is μ₀) (G : GridData L sc) (t : T) {v : HeightOneSpectrum (𝓞 D.host.F)}
    (hv : ∀ w ∈ locPl G t, w.under (𝓞 D.host.F) ≠ v) : GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.CharUnramAt D (L.mu t (0 + 1)) v := by sorry

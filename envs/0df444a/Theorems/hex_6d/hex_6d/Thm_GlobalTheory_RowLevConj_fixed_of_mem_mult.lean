-- Prove2me | Theorems.hex_6d.hex_6d.Thm_GlobalTheory_RowLevConj_fixed_of_mem_mult
-- name    : GlobalTheory.RowLevConj.fixed_of_mem_mult
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:53:39.799248+00:00
-- url     : https://prove2.me/theorems/6d6dd468-aa57-5745-885e-aad9f957ec20
-- title:
--   Row Lev Conj: fixed of mem mult
-- statement:
--   The Row Lev Conj construction uses the fixed of mem mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RowsAtLevelsFixedPrincipalCongruenceTypePlaces.lean#L311-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RowsAtLevelsFixedPrincipalCongruenceTypePlaces.lean#L311-L318

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLiftAt
import Definitions.hex_1d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesConjOfAdm
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlacesInjective
import Definitions.hex_8a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryConjugatorOfSplitIdempotents
import Definitions.hex_db.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralIdempotentSplitPlaceCmFiniteAdeles
import Definitions.hex_e0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceProjectionEqZeroOfPlaceComponentEqZero
import Definitions.hex_94.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelesCmFieldEqZeroOfComponents
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_60.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldFiniteAdeleTensorEquivMemIntegralAdeles
import Definitions.hex_4a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRectangularConjInstanceMatrixStandardPsi
import Definitions.hex_a8.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaximalCompactOfTrivialOffSplitPair
import Definitions.hex_7f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ResidueCmFieldFiniteAdeleTensorEquivEqNatCast
import Definitions.hex_1d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateMaximalCompactMemParahoricLevel
import Definitions.hex_e0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperLeftBlockEqOneIffOfFullRank
import Definitions.hex_3b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowsAtLevelsFixedPrincipalCongruenceTypePlaces
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.TypeRec GlobalTheory.TypeVec
attribute [local instance] GlobalTheory.TypeRec.factG Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RowLevConj
variable {D : D7}

theorem GlobalTheory.RowLevConj.fixed_of_mem_mult {V : HSp D} {S : D.what₂.Tau → _} {θ} (M : Mult.DSModel V S) (J : Set (Formalism.L2.Theta.GA D V))
    (χ : Formalism.L2.Theta.GA D V → ℂ) {κ : Formalism.L2.Theta.GA D V} (hκ : κ ∈ J) (hχ : χ κ = 1) {Tm : Mult.MMap M}
    (hT : Tm ∈ Mult.Mult θ M J χ) (v : M.Vec) (g : Formalism.L2.Theta.GA D V) : Tm v (g * κ) = Tm v g := by sorry

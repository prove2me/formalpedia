-- Prove2me | Theorems.hex_84.hex_2f.Thm_GlobalTheory_DefClassFin_cover_of_relIndex
-- name    : GlobalTheory.DefClassFin.cover_of_relIndex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:09:36.257232+00:00
-- url     : https://prove2.me/theorems/842f4183-87a5-5237-80c2-3c3968a9da64
-- title:
--   Def Class Fin: cover of rel Index
-- statement:
--   The Def Class Fin construction uses the cover of rel Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDoubleCosetDefiniteHermitianFormLevel.lean#L44-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDoubleCosetDefiniteHermitianFormLevel.lean#L44-L59

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_30.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieMultLabelRank
import Definitions.hex_1d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryCentralizerOfCommutePadicPointsSpliStatement
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionModuleStructure
import Definitions.hex_16.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TC
import Definitions.hex_eb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BorelFiniteClassNumberCentraliserTorusStatement
import Definitions.hex_39.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialZeroLocusCoordinatesStatement
import Definitions.hex_c5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ClassNumberFiniteHolds
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetDefiniteHermitianFormLevel
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_ac.hex_82.Thm_GlobalTheory_TwFin_prod
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
open scoped Pointwise
open GlobalTheory GlobalTheory.DefClassFin

theorem GlobalTheory.DefClassFin.cover_of_relIndex {A B : Type} [Group A] [Group B] (Γ : Subgroup (A × B)) (K₁ : Subgroup A)
    (K₂ K' : Subgroup B) (hK : K'.relIndex K₂ ≠ 0) (S : Set (A × B)) (hS : S.Finite)
    (h : ∀ g, ∃ γ ∈ Γ, ∃ s ∈ S, ∃ k ∈ K₁.prod K₂, g = γ * s * k) :
    ∃ S' : Set (A × B), S'.Finite ∧ ∀ g, ∃ γ ∈ Γ, ∃ s ∈ S', ∃ k ∈ K₁.prod K', g = γ * s * k := by sorry

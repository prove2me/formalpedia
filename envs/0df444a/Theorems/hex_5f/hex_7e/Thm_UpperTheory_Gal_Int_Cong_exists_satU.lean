-- Prove2me | Theorems.hex_5f.hex_7e.Thm_UpperTheory_Gal_Int_Cong_exists_satU
-- name    : UpperTheory.Gal.Int.Cong.exists_satU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:50:36.850328+00:00
-- url     : https://prove2.me/theorems/5f7e183e-63e4-580c-8472-42f70451e92d
-- title:
--   Cong: exists sat U
-- statement:
--   The Cong construction uses the exists sat U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CongruenceOddLevel/ExistsTestOp.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CongruenceOddLevel/ExistsTestOp.lean#L58-L62

import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LimWPhi
import Definitions.hex_0c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelAwayAdapted
import Definitions.hex_cd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueSplitPlaceComponentDefiniteUnitaryStatement
import Definitions.hex_c9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalOperatorActsByLocalComponentScalarStatement
import Definitions.hex_4e.hex_54.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SphericalOperatorsExist
import Definitions.hex_f4.hex_78.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_CAllFin
import Definitions.hex_1e.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_ExistsTestOp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.CongW
open GroundTheory.Automorphic.Spherical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Cong
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}

theorem UpperTheory.Gal.Int.Cong.exists_satU {U : Submodule ℂ (UA E a → ℂ)} (hU : IsAutRepU U) {w : HeightOneSpectrum (𝓞 E)} (hw : IsSplitAt w)
    (h : ∃ φ ∈ U, φ ≠ 0 ∧ ∀ x ∈ locU a w, cLoc w x ∈ GlobalTheory.LFun.KGL w a → RU E a x φ = φ) : ∃ B, SatU U w B := by sorry

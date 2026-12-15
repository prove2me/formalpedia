-- Prove2me | Theorems.hex_b8.hex_4e.Thm_GlobalTheory_LadicPair_cT_cLoc_conjSrc_mul
-- name    : GlobalTheory.LadicPair.cT_cLoc_conjSrc_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:42:11.515461+00:00
-- url     : https://prove2.me/theorems/b84e330b-0c4c-5e4b-99ed-2f7256143636
-- title:
--   Ladic Pair: c T c Loc conj Src mul
-- statement:
--   The Ladic Pair construction uses the c T c Loc conj Src mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CLocEqOneOfNotOverPair.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CLocEqOneOfNotOverPair.lean#L27-L37

import Mathlib
import Definitions.hex_2a.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OverPair
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvectorSmallSubFiniteEigenApproxInequalityStatement
import Definitions.hex_ae.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowValAdd
import Definitions.hex_89.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeLeOfMemDualWeylLattice
import Definitions.hex_ef.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAlgebraicFormWeightLevelSmoothAtPlaceStatement
import Definitions.hex_ab.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAutomorphicOfWeightOfNonzeroFixedFinPartFormStatement
import Definitions.hex_b8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenFormEqFiniteSumAutRepEigenFormsStatement
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_5b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CLocEqOneOfNotOverPair
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_49.hex_d1.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_transpose
import Theorems.hex_f4.hex_fd.Thm_GlobalTheory_HasLogGrowthEntries_transpose
import Theorems.hex_f4.hex_34.Thm_GlobalTheory_IsLogBounded_transpose
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongW Formalism.UG GlobalTheory.DefU GlobalTheory.PRep GlobalTheory.CongSc
open GlobalTheory GlobalTheory.LadicPair
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]
variable [IsCMField E]

theorem GlobalTheory.LadicPair.cT_cLoc_conjSrc_mul {n : ℕ} (g : UA E n) (u : HeightOneSpectrum (𝓞 E)) :
    Matrix.transpose (((cLoc (conjSrc (IsCMField.complexConj E).toRingEquiv u) g : GL (Fin n) _) :
        Matrix (Fin n) (Fin n) _).map (conjLoc (IsCMField.complexConj E).toRingEquiv u)) *
      ((cLoc u g : GL (Fin n) (u.adicCompletion E)) : Matrix (Fin n) (Fin n) (u.adicCompletion E)) = 1 := by sorry

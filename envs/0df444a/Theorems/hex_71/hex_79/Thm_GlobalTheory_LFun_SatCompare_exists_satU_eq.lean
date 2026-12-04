-- Prove2me | Theorems.hex_71.hex_79.Thm_GlobalTheory_LFun_SatCompare_exists_satU_eq
-- name    : GlobalTheory.LFun.SatCompare.exists_satU_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:22:11.981896+00:00
-- url     : https://prove2.me/theorems/71790377-a44d-584e-8599-487363b0aec5
-- title:
--   Sat Compare: exists sat U eq
-- statement:
--   The Sat Compare construction uses the exists sat U eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasSatakeGLOfIsSatVecGL.lean#L392-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasSatakeGLOfIsSatVecGL.lean#L392-L447

import Mathlib
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeVecMemFixed
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealWeight
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_ae.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSubquotientOfSameSphericalHeckeEigenvaluesStatement
import Definitions.hex_c1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CommutativeHeckeActsByScalarOnFixedVectorsStatement
import Definitions.hex_00.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPointsStatement
import Definitions.hex_9b.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentFiniteOfTriangularSignedIndicatorsStatement
import Definitions.hex_81.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitarySatakeTransformIsLaurentPolynomialStatement
import Definitions.hex_55.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryIwasawaCellBoundSmallTorusDoubleCosetStatement
import Definitions.hex_bf.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetOfGLintDoubleCosetStatement
import Definitions.hex_e3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSymmetricElementaryDivisorsUnitaryStatement
import Definitions.hex_95.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMultisetSatakeEigenvalueEqStatement
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_66.hex_e7.Thm_Formalism_UG_Final_DosetIndMem
import Theorems.hex_d9.hex_45.Thm_Formalism_UG_Final_HeckeConvMem
import Theorems.hex_07.hex_fc.Thm_Formalism_UG_P_isCommensurated_integral_unitary_of_unramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.SatCompare
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp NumberField IsDedekindDomain
open GlobalTheory.InertThetaCompare GlobalTheory.IndefiniteRowSideFullHecke.InertPlaceSetting
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q n : ℕ}

theorem GlobalTheory.LFun.SatCompare.exists_satU_eq (hU : IsUnramInv ϖ σ q) (l : Hecke ℂ (KU σ n) →ₗ[ℂ] ℂ)
    (h1 : l ⟨_, Final.DosetIndMem _ _ ℂ 1⟩ = 1)
    (hm : ∀ f f' : Hecke ℂ (KU σ n),
      l ⟨_, Final.HeckeConvMem _ _ ℂ (P.isCommensurated_integral_unitary_of_unramified hU n) _ f.2 _ f'.2⟩ = l f * l f') :
    ∃ α : Fin (n / 2) → ℂˣ, ∀ f : Hecke ℂ (KU σ n), l f = SatU ϖ q f.1 fun i => (α i : ℂ) := by sorry

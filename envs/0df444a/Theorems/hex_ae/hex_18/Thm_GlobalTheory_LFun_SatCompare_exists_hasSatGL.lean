-- Prove2me | Theorems.hex_ae.hex_18.Thm_GlobalTheory_LFun_SatCompare_exists_hasSatGL
-- name    : GlobalTheory.LFun.SatCompare.exists_hasSatGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:23:16.160566+00:00
-- url     : https://prove2.me/theorems/ae182e22-ff50-5804-b4bf-f84deb3e3347
-- title:
--   Sat Compare: exists has Sat GL
-- statement:
--   The Sat Compare construction uses the exists has Sat GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasSatakeGLOfIsSatVecGL.lean#L237-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasSatakeGLOfIsSatVecGL.lean#L237-L272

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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open GlobalTheory.WeylGL
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V} {ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) W}
  {B : Multiset ℂˣ}

theorem GlobalTheory.LFun.SatCompare.exists_hasSatGL (hπ : IsIrrSmooth π) (hf : FiniteDimensional ℂ (fixed π (KGL w n)))
    (hs : LGrp.IsSpherical π (KGL w n)) : ∃ B, HasSatGL w π B := by sorry

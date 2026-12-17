-- Prove2me | Theorems.hex_57.hex_57.Thm_P2M_GlobalTheory_DefFibre_vAdd_pow__12234ff3a654
-- name    : P2M_GlobalTheory_DefFibre_vAdd_pow__12234ff3a654
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:15:08.057159+00:00
-- url     : https://prove2.me/theorems/5757186b-175f-52cf-9040-50e1a2d624cc
-- title:
--   P2 M Global Theory Def Fibre v Add pow  12234ff3a654: P2 M Global Theory Def Fibre v Add pow  12234ff3a654
-- statement:
--   The P2 M Global Theory Def Fibre v Add pow  12234ff3a654 construction uses the P2 M Global Theory Def Fibre v Add pow  12234ff3a654 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteCaseCuspFormFibreSlopeGeBound.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteCaseCuspFormFibreSlopeGeBound.lean#L21-L23

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyDefiniteRationalPointDataComponentStatement
import Definitions.hex_85.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveDualWeylTensorCuspFormsRationalPoStatement
import Definitions.hex_23.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCoordinatesFormsAndFibreNormBoundStatement
import Definitions.hex_89.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDualDetLieEqNegFlatSectionDegreeStatement
import Definitions.hex_cb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDegreeGeHalfDetLieDefinitePointStatement
import Definitions.hex_90.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreActionPreservesAdelicMatricesStatement
import Definitions.hex_32.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeDualWeylFibreLatticeGeStatement
import Definitions.hex_9e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeLatticeOfLocalMatrixFamilyStatement
import Definitions.hex_39.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCaseCuspFormFibreSlopeGeBound
import Theorems.hex_d4.hex_b1.Thm_P2M_Formalism_MainNotions_Gaps_SizeBoundsAlt_vAdd_pow__fc99d55bb71f
import Theorems.hex_24.hex_87.Thm_P2M_GlobalTheory_LatDetDeg_vAdd_pow__549e52d9a530

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt
  GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
open GlobalTheory GlobalTheory.DefFibre

theorem P2M_GlobalTheory_DefFibre_vAdd_pow__12234ff3a654 {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (x : K) (n : ℕ) :
    vAdd w (x ^ n) = n * vAdd w x := by sorry

alias «GlobalTheory».«DefFibre».«vAdd_pow'» := P2M_GlobalTheory_DefFibre_vAdd_pow__12234ff3a654

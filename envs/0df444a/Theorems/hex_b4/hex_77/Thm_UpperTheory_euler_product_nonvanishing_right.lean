-- Prove2me | Theorems.hex_b4.hex_77.Thm_UpperTheory_euler_product_nonvanishing_right
-- name    : UpperTheory.euler_product_nonvanishing_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:07:03.850402+00:00
-- url     : https://prove2.me/theorems/b4774a69-1b94-5cb2-8de7-5bdb5f2e127e
-- title:
--   Upper Theory: euler product nonvanishing right
-- statement:
--   The Upper Theory construction uses the euler product nonvanishing right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/EulerProductNonvanishingRight.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/EulerProductNonvanishingRight.lean#L14-L33

import Definitions.hex_cd.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_AdjointEta_EtaOK
import Definitions.hex_4a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerLLocPolyNeZeroFarRight
import Definitions.hex_0b.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EulerProductNonvanishingRight
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.SmGL
open UpperTheory.V.Z.Gam UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter GlobalTheory.HenQ UpperTheory.V.Z.Inf UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.Ad
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.LocalField
open GroundTheory.Automorphic.GodementSection (localChar)
open Ad3P.DihedralUnramifiedPlaces (toH)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL

theorem UpperTheory.euler_product_nonvanishing_right :
    ∀ (D : Ad3.Dat) (c : HeckeCharacter ℚ) (S : Set Ad3.Pl) (s : ℂ), 2 < s.re → eulerL ℚ (par D (toH c)) S s ≠ 0 := by sorry

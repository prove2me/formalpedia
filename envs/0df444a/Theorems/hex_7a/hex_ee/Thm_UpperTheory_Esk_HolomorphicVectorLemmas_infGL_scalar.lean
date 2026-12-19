-- Prove2me | Theorems.hex_7a.hex_ee.Thm_UpperTheory_Esk_HolomorphicVectorLemmas_infGL_scalar
-- name    : UpperTheory.Esk.HolomorphicVectorLemmas.infGL_scalar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T15:25:38.439361+00:00
-- url     : https://prove2.me/theorems/7aeea712-2603-54c4-9cbf-18017ef3a719
-- title:
--   Holomorphic Vector Lemmas: inf GL scalar
-- statement:
--   The Holomorphic Vector Lemmas construction uses the inf GL scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/LoweringOperatorRelationHolomorphic.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/LoweringOperatorRelationHolomorphic.lean#L16-L31

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_bd.hex_7c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_LoweringOperatorRelationHolomorphic
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_ec.hex_bc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_scalar
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc Topology
open scoped Matrix
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HolomorphicVectorLemmas
open UpperTheory.V.TR
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.Esk.HolomorphicVectorLemmas.infGL_scalar (u : (Rinf F)ˣ) :
    infGL F 2 (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = Matrix.GeneralLinearGroup.scalar (Fin 2) (infId F u) := by sorry

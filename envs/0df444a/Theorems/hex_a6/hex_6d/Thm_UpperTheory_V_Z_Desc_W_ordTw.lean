-- Prove2me | Theorems.hex_a6.hex_6d.Thm_UpperTheory_V_Z_Desc_W_ordTw
-- name    : UpperTheory.V.Z.Desc.W.ordTw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T03:06:07.403792+00:00
-- url     : https://prove2.me/theorems/a66d32ec-d563-5b2d-9987-92088304b08d
-- title:
--   W: ord Tw
-- statement:
--   The W construction uses the ord Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalDescent/SphericalTwists/UnramifiedTwists/PrinTw.lean#L38-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalDescent/SphericalTwists/UnramifiedTwists/PrinTw.lean#L38-L51

import Definitions.hex_26.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_SphericalTwists_HodgeTateFromSandwich
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_0c.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_SphericalTwists_UnramifiedTwists_PrinTw
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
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
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Af UpperTheory.V.Z.Win UpperTheory.Zero.LLC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Z.Desc.W

theorem UpperTheory.V.Z.Desc.W.ordTw :
    UpperTheory.V.Z.Desc.W.OrdTw := by sorry

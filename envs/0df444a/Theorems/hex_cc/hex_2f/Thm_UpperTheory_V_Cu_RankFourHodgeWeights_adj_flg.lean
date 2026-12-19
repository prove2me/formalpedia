-- Prove2me | Theorems.hex_cc.hex_2f.Thm_UpperTheory_V_Cu_RankFourHodgeWeights_adj_flg
-- name    : UpperTheory.V.Cu.RankFourHodgeWeights.adj_flg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T03:49:24.640649+00:00
-- url     : https://prove2.me/theorems/cc2fcdfd-af38-56d0-9127-4a5ebedfb02e
-- title:
--   Rank Four Hodge Weights: adj flg
-- statement:
--   The Rank Four Hodge Weights construction uses the adj flg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/HyperbolicOrthogonalEntrySqSubSqEqOne.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/HyperbolicOrthogonalEntrySqSubSqEqOne.lean#L20-L23

import Definitions.hex_e4.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_OverOf4
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_5e.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_HyperbolicOrthogonalEntrySqSubSqEqOne
import Theorems.hex_e1.hex_d0.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_adj
import Theorems.hex_3f.hex_ff.Thm_Formalism_FourierDecayAlt_P_LEx1_adj
import Theorems.hex_d2.hex_ef.Thm_Formalism_FourierDecayAlt_P_LEx2_adj
import Theorems.hex_7a.hex_3a.Thm_Formalism_L2_G_Pend_adj
import Theorems.hex_1b.hex_4f.Thm_Formalism_L2_SG_Pf_BunEx_Unip_adj
import Theorems.hex_cd.hex_c4.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_adj
import Theorems.hex_51.hex_78.Thm_GlobalTheory_HeckeTate_IsUnimod_adj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.RankFourHodgeWeights
variable {R : Type} [CommRing R]

theorem UpperTheory.V.Cu.RankFourHodgeWeights.adj_flg (x σ : R) : adj (flg x σ) = !![1, 0, 0, 0; -σ, 1, 0, 0; 0, x, 1, 0; -x, x * σ, σ, 1] := by sorry

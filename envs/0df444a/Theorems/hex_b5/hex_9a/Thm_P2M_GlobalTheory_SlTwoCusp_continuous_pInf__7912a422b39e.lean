-- Prove2me | Theorems.hex_b5.hex_9a.Thm_P2M_GlobalTheory_SlTwoCusp_continuous_pInf__7912a422b39e
-- name    : P2M_GlobalTheory_SlTwoCusp_continuous_pInf__7912a422b39e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:52:02.361005+00:00
-- url     : https://prove2.me/theorems/b59ae2cf-9ffb-574b-a9f7-6287abd328e9
-- title:
--   P2 M Global Theory Sl Two Cusp continuous p Inf  7912a422b39e: P2 M Global Theory Sl Two Cusp continuous p Inf  7912a422b39e
-- statement:
--   The P2 M Global Theory Sl Two Cusp continuous p Inf  7912a422b39e construction uses the P2 M Global Theory Sl Two Cusp continuous p Inf  7912a422b39e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousOfIsOpenStab.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousOfIsOpenStab.lean#L16-L20

import Definitions.hex_20.hex_06.Def_CompanionTheory_EightfoldTheory_VariationTheory_PublishedTheorems_ImportsAlt
import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Mathlib
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_d7.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousOfIsOpenStab
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.UnitaryBC UpperTheory.V.Af UpperTheory.V
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.SlTwoCusp
open Topology

theorem P2M_GlobalTheory_SlTwoCusp_continuous_pInf__7912a422b39e (F : Type) [Field F] [NumberField F] [IsTotallyReal F] : Continuous (TR.pInf F) := by sorry

alias «GlobalTheory».«SlTwoCusp».«continuous_pInf'» := P2M_GlobalTheory_SlTwoCusp_continuous_pInf__7912a422b39e

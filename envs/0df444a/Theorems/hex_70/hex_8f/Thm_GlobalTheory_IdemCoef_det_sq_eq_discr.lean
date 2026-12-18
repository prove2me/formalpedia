-- Prove2me | Theorems.hex_70.hex_8f.Thm_GlobalTheory_IdemCoef_det_sq_eq_discr
-- name    : GlobalTheory.IdemCoef.det_sq_eq_discr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T21:57:16.944864+00:00
-- url     : https://prove2.me/theorems/708ff7a0-0539-5ed7-828d-4c9456f899df
-- title:
--   Idem Coef: det sq eq discr
-- statement:
--   The Idem Coef construction uses the det sq eq discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEmbeddingDualBasisExists.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEmbeddingDualBasisExists.lean#L67-L75

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbedding
import Definitions.hex_20.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingDualBasisExists
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.IdemCoef

theorem GlobalTheory.IdemCoef.det_sq_eq_discr (E : Type) [Field E] [NumberField E] {n : ℕ} (b : Module.Basis (Fin n) ℤ (𝓞 E))
    (e : Fin n ≃ (E →+* ℂ)) : (Matrix.of fun i j => e j (b i : E)).det ^ 2 = (discr E : ℂ) := by sorry

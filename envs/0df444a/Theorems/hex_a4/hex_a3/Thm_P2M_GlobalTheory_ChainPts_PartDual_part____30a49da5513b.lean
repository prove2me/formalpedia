-- Prove2me | Theorems.hex_a4.hex_a3.Thm_P2M_GlobalTheory_ChainPts_PartDual_part____30a49da5513b
-- name    : P2M_GlobalTheory_ChainPts_PartDual_part____30a49da5513b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:52:02.269344+00:00
-- url     : https://prove2.me/theorems/a4a3dc02-5747-538a-b08e-4b02a24c0596
-- title:
--   P2 M Global Theory Chain Pts Part Dual part    30a49da5513b: P2 M Global Theory Chain Pts Part Dual part    30a49da5513b
-- statement:
--   The P2 M Global Theory Chain Pts Part Dual part    30a49da5513b construction uses the P2 M Global Theory Chain Pts Part Dual part    30a49da5513b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalModelEmbeddingDecompUnique.lean#L82-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalModelEmbeddingDecompUnique.lean#L82-L83

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_d1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameLocal
import Definitions.hex_56.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalModelEmbeddingDecompUnique
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
open GlobalTheory.Twist (resM app_resM resM_resM resM_smul sec_ext_of_cover resM_self)
open scoped Classical
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.PartDual
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]

theorem P2M_GlobalTheory_ChainPts_PartDual_part____30a49da5513b {n : ℕ} (c : Fin n → Γ(B.X, ⊤)) (b : Fin n → Λ) (M : AM B Λ) (h : eA M c b ≫ eA M c b = eA M c b) :
    partπ c b M h ≫ partι c b M = eA M c b := by sorry

alias «GlobalTheory».«ChainPts».«PartDual».«partπ_ι» := P2M_GlobalTheory_ChainPts_PartDual_part____30a49da5513b

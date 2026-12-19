-- Prove2me | Theorems.hex_90.hex_df.Thm_GlobalTheory_HeckeTh_dl_cong
-- name    : GlobalTheory.HeckeTh.dl_cong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T14:57:48.829879+00:00
-- url     : https://prove2.me/theorems/90dfd8ca-2a2c-5a80-a576-a1f4af45a6e0
-- title:
--   Hecke Th: dl cong
-- statement:
--   The Hecke Th construction uses the dl cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaOperatorHeckeTQEqUAddVTwist.lean#L385-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaOperatorHeckeTQEqUAddVTwist.lean#L385-L404

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_42.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionUpperTriangularActionStatement
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_3c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFunctionalValueModPrimePowDiamondIndepende
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_2e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctions
import Definitions.hex_20.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsThBActSgDDiamIff
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslationStatement
import Definitions.hex_61.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerClassEqImpPowRatioStatement
import Definitions.hex_b5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerRootOfInvariantTInvariantStatement
import Definitions.hex_a1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogDerivQExpansionMulPrimePowCongrStatement
import Definitions.hex_7b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOperatorHeckeTQEqUAddVTwist
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups Matrix
noncomputable section
open GlobalTheory GlobalTheory.HeckeTh
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.HeckeTh.dl_cong [IsAlgClosed Ω] (X : Tower Ω ε) (A : ValuationSubring Ω) {N l n : ℕ} [hl : Fact l.Prime]
    (hlA : (l : Ω) ∈ A.nonunits) (hl2 : l ≠ 2) (hlN : ¬ l ∣ N) (y f : X.Kˣ) (k : ℕ)
    (hyI : Inv X (CongruenceSubgroup.Gamma1 (N * l ^ n)) (y : X.K))
    (hfI : Inv X (CongruenceSubgroup.Gamma1 (N * l ^ n)) (f : X.K)) (hy : Dlt X N l n (y : X.K))
    (hf : Dlt X N l n (f : X.K)) (u : X.Kˣ) (hu : (f : X.K) = (y : X.K) ^ k * (u : X.K) ^ l ^ n)
    {ψ φ : HahnSeries ℚ Ω} (hψ : IsDl X A l n 1 (y : X.K) ψ) (hφ : IsDl X A l n 1 (f : X.K) φ) (r : ℚ) :
    CgA A l n (((k : Ω) • ψ).coeff r) (φ.coeff r) := by sorry

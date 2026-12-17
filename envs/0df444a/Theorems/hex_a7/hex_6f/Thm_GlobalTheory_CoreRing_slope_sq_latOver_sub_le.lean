-- Prove2me | Theorems.hex_a7.hex_6f.Thm_GlobalTheory_CoreRing_slope_sq_latOver_sub_le
-- name    : GlobalTheory.CoreRing.slope_sq_latOver_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:43:08.954693+00:00
-- url     : https://prove2.me/theorems/a76f0701-79f7-5163-91e4-6a1786dff173
-- title:
--   Core Ring: slope sq lat Over sub le
-- statement:
--   The Core Ring construction uses the slope sq lat Over sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormLatticeSlopeSqGoodCoverLeCore.lean#L18-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormLatticeSlopeSqGoodCoverLeCore.lean#L18-L149

import Mathlib
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_32.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeOfDifferentSmul
import Definitions.hex_52.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverCuspFormPullbackInjectiveDescentStatement
import Definitions.hex_a7.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelLiftModuliLawsOfCoreStatement
import Definitions.hex_d4.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepLevelCoverPrincipalLevelLawsGaloisStatement
import Definitions.hex_7b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueCuspFormPullbackGoodCoverStatement
import Definitions.hex_94.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormLatticeSlopeSqGoodCoverLeCore
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CovTop GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
noncomputable section
open GlobalTheory GlobalTheory.CoreRing
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.CoreRing.slope_sq_latOver_sub_le : ∀ (D : D7) (T : CoreJ D) (j : ℕ) (Y : Deep T.toCore j) (e : ℕ) (o : ℝ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) (S : Set (T.R j)), LawsJ T → InR D j → Y.Good e o → Dom a n → S ⊆ (T.cuspA j a n : Set (T.R j)) → GoodW (T.U j) (xiR D) (T.V j) (T.dict j) (wtZ a n) → GoodW Y.U (xiR D) (fun _ => D.sp.W j) Y.dict (wtZ a n) → slope_sq (Y.nrm (wtZ a n)) (Y.latOver (wtZ a n) S) - 2 * (Real.log |(discr Y.d.c₂.F : ℝ)| / Module.finrank ℚ Y.d.c₂.F) ≤ slope_sq (normW (T.U j) (xiR D) (T.V j) (T.dict j) (wtZ a n)) (latW (T.U j) (wtZ a n) ⊓ ((Submodule.span T.Q.c.F S).comap (cuspW (T.Q.Xo j) T.Q.c (T.U j) (wtZ a n)).subtype).restrictScalars (𝓞 T.Q.c.F)) := by sorry

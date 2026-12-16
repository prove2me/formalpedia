-- Prove2me | Theorems.hex_a0.hex_42.Thm_GlobalTheory_CovTop_PullLat_levPull_of_pull
-- name    : GlobalTheory.CovTop.PullLat.levPull_of_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:55:56.350486+00:00
-- url     : https://prove2.me/theorems/a0421585-9e74-5287-bfc3-54d01b8ad423
-- title:
--   Pull Lat: lev Pull of pull
-- statement:
--   The Pull Lat construction uses the lev Pull of pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackMemCuspFormSupLatticeIff.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackMemCuspFormSupLatticeIff.lean#L16-L23

import Mathlib
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NvalNonnegIff
import Definitions.hex_23.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralRuleRuleBaseChangeCoeffFieldIffStatement
import Definitions.hex_a3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RuleBaseChangeSectionValuesSemilinear
import Definitions.hex_af.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackMemCuspFormSupLatticeIff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.AllWt GlobalTheory.CovTop
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.PullLat
variable {D : D7}

theorem GlobalTheory.CovTop.PullLat.levPull_of_pull {T : Core D} {j : ℕ} (Y : Deep T j) {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : T.R j}
    (hf : f ∈ sec (T.Q.Xo j) T.Q.c a n) {g : Rul Y.d.Xo₂ Y.d.c₂} (hp : Y.Pull f g) :
    GlobalTheory.LevPull.Pull Y.d (GlobalTheory.FieldBC.rulBC Y.hle f) g := by sorry

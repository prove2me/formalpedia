-- Prove2me | Theorems.hex_7d.hex_bb.Thm_GlobalTheory_ThKReV_nonzero_of_reG
-- name    : GlobalTheory.ThKReV.nonzero_of_reG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:14:26.819038+00:00
-- url     : https://prove2.me/theorems/7dbb16ca-538f-5848-adda-b16cec7bccc4
-- title:
--   Th KRe V: nonzero of re G
-- statement:
--   The Th KRe V construction uses the nonzero of re G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroThetaLiftRelevantSpace.lean#L18-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroThetaLiftRelevantSpace.lean#L18-L67

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThetaLiftTransfer
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_54.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockDenseGoodStatement
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroThetaLiftRelevantSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThKReV

theorem GlobalTheory.ThKReV.nonzero_of_reG : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (V : Spc F E a) (V' : Spc F E a') (W : Spc F E (a + a')), IsTriple B G X om om' →
    IsTriple B (reG G V V' W) X om om' → G.p = 0 → (∃ Φ ∈ PolData B (reG G V V' W).M, (reG G V V' W).M.I om Φ ≠ 0) →
    ∃ Φ ∈ PolData B G.M, G.M.I om Φ ≠ 0 := by sorry

-- Prove2me | Theorems.hex_80.hex_04.Thm_GlobalTheory_T_exists_nonzero_theta_relevant
-- name    : GlobalTheory.T.exists_nonzero_theta_relevant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:30:16.555207+00:00
-- url     : https://prove2.me/theorems/80045cdb-529a-5ac2-bd14-c46210f2299a
-- title:
--   T: exists nonzero theta relevant
-- statement:
--   The T construction uses the exists nonzero theta relevant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroThetaRelevantStatement.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroThetaRelevantStatement.lean#L10-L14

import Mathlib
import Definitions.hex_63.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaRelevant
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_28.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaRelevantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_nonzero_theta_relevant : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (V : Spc F E a) (V' : Spc F E a')
    (W : Spc F E (a + a')), IsTriple B G X om om' → IsTriple B (reG G V V' W) X om om' →
    (∃ Φ ∈ PolData B (reG G V V' W).M, (reG G V V' W).M.I om Φ ≠ 0) → ∃ Φ ∈ PolData B G.M, G.M.I om Φ ≠ 0 := by sorry

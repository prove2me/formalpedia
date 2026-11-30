-- Prove2me | Theorems.hex_cb.hex_7c.Thm_GlobalTheory_Amp_YjInv_N_detj
-- name    : GlobalTheory.Amp.YjInv.N_detj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:21:43.044445+00:00
-- url     : https://prove2.me/theorems/cb7ca408-5bc7-5c6d-9b58-d69727bdc557
-- title:
--   Yj Inv: N detj
-- statement:
--   The Yj Inv construction uses the N detj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagGramNumberNormalizedInvariance.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagGramNumberNormalizedInvariance.lean#L31-L44

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
import Definitions.hex_87.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramNumberNormalizedInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.YInv
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.YjInv
variable {k r j : ℕ}

theorem GlobalTheory.Amp.YjInv.N_detj (hj : j ≤ r) {n : Mat k r} (hn : n ∈ Nset k r) :
    (Matrix.of fun b a : Fin j => n (eI k r (Fin.castLE hj b)) (eI k r (Fin.castLE hj a))).det = 1 := by sorry

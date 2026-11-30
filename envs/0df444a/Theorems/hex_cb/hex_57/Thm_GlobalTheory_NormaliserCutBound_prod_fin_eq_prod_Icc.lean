-- Prove2me | Theorems.hex_cb.hex_57.Thm_GlobalTheory_NormaliserCutBound_prod_fin_eq_prod_Icc
-- name    : GlobalTheory.NormaliserCutBound.prod_fin_eq_prod_Icc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T05:05:59.006056+00:00
-- url     : https://prove2.me/theorems/cb57d107-f527-5b2f-8892-28f58bdd6b86
-- title:
--   Normaliser Cut Bound: prod fin eq prod Icc
-- statement:
--   The Normaliser Cut Bound construction uses the prod fin eq prod Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ProdFinEqProdIcc.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ProdFinEqProdIcc.lean#L11-L16

import Mathlib
import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_43.hex_e9.Def_Formalism_HermitianCurvature_StatementI
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_Imports
import Definitions.hex_db.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TwoBracketsLePowMulProdEntries
import Definitions.hex_d9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdFinEqProdIcc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Finset
open GlobalTheory GlobalTheory.NormaliserCutBound

theorem GlobalTheory.NormaliserCutBound.prod_fin_eq_prod_Icc (n : ℕ) (f : Fin n → ℝ) (g : ℕ → ℝ)
    (h : ∀ s : Fin n, g (s.val + 1) = f s) : ∏ s, f s = ∏ s ∈ Finset.Icc 1 n, g s := by sorry

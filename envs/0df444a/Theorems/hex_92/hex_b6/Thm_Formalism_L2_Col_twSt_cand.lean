-- Prove2me | Theorems.hex_92.hex_b6.Thm_Formalism_L2_Col_twSt_cand
-- name    : Formalism.L2.Col.twSt_cand
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T05:44:45.591486+00:00
-- url     : https://prove2.me/theorems/92b66391-1e7c-57bf-964f-86b98fe87613
-- title:
--   Col: tw St cand
-- statement:
--   The Col construction uses the tw St cand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwOk.lean#L158-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwOk.lean#L158-L168

import Definitions.hex_c2.hex_43.Def_Formalism_LocalToGlobal_Columns_ChainTwL
import Definitions.hex_7c.hex_3f.Def_Formalism_LocalToGlobal_Columns_ChainOneOkF
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
open Classical
variable {Ch sel mu cst}

theorem Formalism.L2.Col.twSt_cand {m2 i : ℕ} (hi : i + 1 ≤ m2) (hN : TwNormAt (Ch := Ch) (cst := cst) (twSt Ch sel mu cst m2 i))
    (b : (twSt Ch sel mu cst m2 (i + 1)).β) (P : rowSG Pr sel mu) (hP : P.1 ∉ Pr.vGs) :
    TwBdd (Pr := Pr) (i + 1) P.1 ((twSt Ch sel mu cst m2 (i + 1)).h b P) ∧
      TwNF (Pr := Pr) (i + 1) P.1 ((twSt Ch sel mu cst m2 (i + 1)).h b P) ∧
      (∃ al : (twSt Ch sel mu cst m2 i).β, FiniteSumNonzeroLargeDepth Ch sel mu cst i P ((twSt Ch sel mu cst m2 i).h al P) ((twSt Ch sel mu cst m2 (i + 1)).h b P)) ∧
      prCat (Pr := Pr) cst.sharp (i + 1) P.1 ((twSt Ch sel mu cst m2 (i + 1)).h b P) ≤ GLint X.E (R.N (i + 1)) P.1 := by sorry

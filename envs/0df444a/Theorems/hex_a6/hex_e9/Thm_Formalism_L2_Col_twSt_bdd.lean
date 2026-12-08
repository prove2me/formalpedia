-- Prove2me | Theorems.hex_a6.hex_e9.Thm_Formalism_L2_Col_twSt_bdd
-- name    : Formalism.L2.Col.twSt_bdd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T05:44:58.738676+00:00
-- url     : https://prove2.me/theorems/a6e907ef-e785-5ebb-ba2e-09023f6d0841
-- title:
--   Col: tw St bdd
-- statement:
--   The Col construction uses the tw St bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwOk.lean#L213-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwOk.lean#L213-L225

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

theorem Formalism.L2.Col.twSt_bdd {m2 : ℕ} (hN : ∀ i, i < m2 → TwNormAt (Ch := Ch) (cst := cst) (twSt Ch sel mu cst m2 i)) :
    ∀ (j : ℕ) (b : (twSt Ch sel mu cst m2 j).β) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs →
      TwBdd (Pr := Pr) j P.1 ((twSt Ch sel mu cst m2 j).h b P)
  := by sorry

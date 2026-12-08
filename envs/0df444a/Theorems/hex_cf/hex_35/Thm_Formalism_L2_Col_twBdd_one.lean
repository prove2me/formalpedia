-- Prove2me | Theorems.hex_cf.hex_35.Thm_Formalism_L2_Col_twBdd_one
-- name    : Formalism.L2.Col.twBdd_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:44:41.861065+00:00
-- url     : https://prove2.me/theorems/cf35291f-9983-5183-bee9-8f97210ff659
-- title:
--   Col: tw Bdd one
-- statement:
--   The Col construction uses the tw Bdd one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwOk.lean#L140-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwOk.lean#L140-L144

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

theorem Formalism.L2.Col.twBdd_one (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)) : TwBdd (Pr := Pr) (R := R) j P 1 := by sorry

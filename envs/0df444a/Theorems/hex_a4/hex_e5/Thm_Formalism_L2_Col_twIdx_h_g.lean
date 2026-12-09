-- Prove2me | Theorems.hex_a4.hex_e5.Thm_Formalism_L2_Col_twIdx_h_g
-- name    : Formalism.L2.Col.twIdx_h_g
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:13:57.917744+00:00
-- url     : https://prove2.me/theorems/a4e54bfc-62db-5610-88c9-7b9bf8e7caec
-- title:
--   Col: tw Idx h g
-- statement:
--   The Col construction uses the tw Idx h g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwMain.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwMain.lean#L19-L21

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}
open Classical

theorem Formalism.L2.Col.twIdx_h_g {j : ℕ} {b : (twIdx Ch sel mu cst m2).β j} {P : rowSG Pr sel mu} (hP : P.1 ∈ Pr.vGs) :
    (twIdx Ch sel mu cst m2).h j b P = 1 := by sorry

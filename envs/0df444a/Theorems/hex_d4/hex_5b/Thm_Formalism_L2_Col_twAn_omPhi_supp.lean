-- Prove2me | Theorems.hex_d4.hex_5b.Thm_Formalism_L2_Col_twAn_omPhi_supp
-- name    : Formalism.L2.Col.twAn_omPhi_supp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:11:55.621596+00:00
-- url     : https://prove2.me/theorems/d45be61e-7fc7-551f-a585-fd96804c12df
-- title:
--   Col: tw An om Phi supp
-- statement:
--   The Col construction uses the tw An om Phi supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L436-L453
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L436-L453

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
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
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}

theorem Formalism.L2.Col.twAn_omPhi_supp {i : ℕ} (P : rowSG Pr sel mu) (hP : P.1 ∉ Pr.vGs) (hal : AutY X R i) (hbe : AutY X R (i + 1))
    (hba : TwBdd (Pr := Pr) i P.1 hal) (hbb : TwBdd (Pr := Pr) (i + 1) P.1 hbe) (y : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1)))
    (h : omPhi Ch sel mu cst i P hal hbe y ≠ 0) (s : Fin (R.N i + cOf R i)) (l : Fin (R.N (i + 1) + cOf R (i + 1))) :
    IntAt P.1 ((qOf P.1 : X.E) ^ (i + 1) * y (Pi.single s 1) l) := by sorry

-- Prove2me | Theorems.hex_d7.hex_ea.Thm_P2M_Formalism_L2_Col_twNormAt_of__575a20a699aa
-- name    : P2M_Formalism_L2_Col_twNormAt_of__575a20a699aa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T06:08:49.634682+00:00
-- url     : https://prove2.me/theorems/d7ea593f-241a-54bd-b477-d838f0b9950e
-- title:
--   P2 M Formalism L2 Col tw Norm At of  575a20a699aa: P2 M Formalism L2 Col tw Norm At of  575a20a699aa
-- statement:
--   The P2 M Formalism L2 Col tw Norm At of  575a20a699aa construction uses the P2 M Formalism L2 Col tw Norm At of  575a20a699aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwOk.lean#L146-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwOk.lean#L146-L156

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

theorem P2M_Formalism_L2_Col_twNormAt_of__575a20a699aa {m2 : ℕ} (hN : TwNormDC Ch sel mu cst m2) (hd : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → TwDegOne X P.1) {i : ℕ} (hi : i < m2)
    (hsrc : ∀ (al : (twSt Ch sel mu cst m2 i).β) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs →
      TwBdd (Pr := Pr) i P.1 ((twSt Ch sel mu cst m2 i).h al P) ∧ TwNF (Pr := Pr) i P.1 ((twSt Ch sel mu cst m2 i).h al P)) :
    TwNormAt (Ch := Ch) (cst := cst) (twSt Ch sel mu cst m2 i) := by sorry

alias «Formalism».«L2».«Col».«twNormAt_of'» := P2M_Formalism_L2_Col_twNormAt_of__575a20a699aa

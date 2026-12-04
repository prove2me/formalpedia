-- Prove2me | Theorems.hex_a4.hex_ab.Thm_Formalism_L2_Col_ocbRanks_step
-- name    : Formalism.L2.Col.ocbRanks_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:10:48.471549+00:00
-- url     : https://prove2.me/theorems/a4ab1189-240d-5c60-9853-3715eef08c96
-- title:
--   Col: ocb Ranks step
-- statement:
--   The Col construction uses the ocb Ranks step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOneB.lean#L232-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOneB.lean#L232-L244

import Definitions.hex_e9.hex_9b.Def_Formalism_LocalToGlobal_Columns_ChainOne
import Definitions.hex_7d.hex_fd.Def_Formalism_LocalToGlobal_Columns_ChainInstS
import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
variable {Ch sel mu cst}

theorem Formalism.L2.Col.ocbRanks_step {m2 i : ℕ} (hm : R.m = m2 + 2) (hi : i < m2) :
    ocbRanks R.k R.m R.t (i + 1) (R.N i) (cOf R (i + 1)) (R.N (i + 1)) := by sorry

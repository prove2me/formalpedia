-- Prove2me | Theorems.hex_bf.hex_c8.Thm_Formalism_L2_Col_twSt_subsingleton
-- name    : Formalism.L2.Col.twSt_subsingleton
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T00:07:43.178652+00:00
-- url     : https://prove2.me/theorems/bfc8e226-e7fe-5354-a724-2bec857c6aab
-- title:
--   Col: tw St subsingleton
-- statement:
--   The Col construction uses the tw St subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwTop.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwTop.lean#L26-L40

import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_47.hex_5f.Def_Formalism_LocalToGlobal_Columns_WithTopLevGTop
import Definitions.hex_40.hex_d2.Def_Formalism_LocalToGlobal_Columns_ChainTwTop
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
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (m2 : ℕ)
open Classical
variable {Ch sel mu cst m2}

theorem Formalism.L2.Col.twSt_subsingleton (hE : twQOff (Pr := Pr) sel mu = ∅) : ∀ j (b b' : (twSt Ch sel mu cst m2 j).β), b = b'
  := by sorry

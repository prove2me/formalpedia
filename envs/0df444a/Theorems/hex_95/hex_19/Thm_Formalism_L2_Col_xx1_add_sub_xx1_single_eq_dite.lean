-- Prove2me | Theorems.hex_95.hex_19.Thm_Formalism_L2_Col_xx1_add_sub_xx1_single_eq_dite
-- name    : Formalism.L2.Col.xx1_add_sub_xx1_single_eq_dite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:18:40.833606+00:00
-- url     : https://prove2.me/theorems/9519b883-45b0-55df-be09-0af29c345d1c
-- title:
--   Col: xx1 add sub xx1 single eq dite
-- statement:
--   The Col construction uses the xx1 add sub xx1 single eq dite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L251-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L251-L261

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem Formalism.L2.Col.xx1_add_sub_xx1_single_eq_dite {n' c' n c : ℕ} (xj : (Fin n' → E) →ₗ[E] (Fin n → E)) (t δ : Loc.FC n' c' n c → E)
    (s : Fin (n' + c')) (l : Fin (n + c)) :
    Loc.xx1 xj (t + δ) (Pi.single s 1) l - Loc.xx1 xj t (Pi.single s 1) l =
      if hf : Loc.IsFree n' n c l.1 s.1 then δ ⟨(l, s), hf⟩ else 0 := by sorry

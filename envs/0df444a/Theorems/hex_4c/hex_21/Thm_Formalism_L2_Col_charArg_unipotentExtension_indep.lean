-- Prove2me | Theorems.hex_4c.hex_21.Thm_Formalism_L2_Col_charArg_unipotentExtension_indep
-- name    : Formalism.L2.Col.charArg_unipotentExtension_indep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:13:04.013907+00:00
-- url     : https://prove2.me/theorems/4c21bc11-c6df-5a56-9f81-334ff6723262
-- title:
--   Col: char Arg unipotent Extension indep
-- statement:
--   The Col construction uses the char Arg unipotent Extension indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L217-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L217-L232

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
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

theorem Formalism.L2.Col.charArg_unipotentExtension_indep {n' c' n c : ℕ} (xj xj' : (Fin n' → E) →ₗ[E] (Fin n → E)) (t : Loc.FC n' c' n c → E) :
    Loc.chArg (Loc.xx1 xj t) = Loc.chArg (Loc.xx1 xj' t) := by sorry

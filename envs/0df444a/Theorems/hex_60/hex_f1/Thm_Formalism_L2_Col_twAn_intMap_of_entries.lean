-- Prove2me | Theorems.hex_60.hex_f1.Thm_Formalism_L2_Col_twAn_intMap_of_entries
-- name    : Formalism.L2.Col.twAn_intMap_of_entries
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:17:39.958565+00:00
-- url     : https://prove2.me/theorems/60f1897e-d35d-5b1d-a55e-98e0dc88fc63
-- title:
--   Col: tw An int Map of entries
-- statement:
--   The Col construction uses the tw An int Map of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L26-L42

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

theorem Formalism.L2.Col.twAn_intMap_of_entries {N M : ℕ} (f : Sp E N →ₗ[E] Sp E M) (h : ∀ s l, IntAt P (f (Pi.single s 1) l)) :
    TwAnIntMap P f := by sorry

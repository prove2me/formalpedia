-- Prove2me | Theorems.hex_d4.hex_85.Thm_Formalism_L2_FormalSeriesBounds_allStart_of_proj
-- name    : Formalism.L2.FormalSeriesBounds.allStart_of_proj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:22:35.731612+00:00
-- url     : https://prove2.me/theorems/d485a26f-0f38-46eb-9c0a-2a80b77f1048
-- title:
--   Formal Series Bounds: all Start of proj
-- statement:
--   The Formal Series Bounds construction uses the all Start of proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePAllStart.lean#L52-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePAllStart.lean#L52-L129

import Definitions.hex_e4.hex_44.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllSet
import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_51.hex_36.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieProj
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_c2.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllStart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ RowTiePE0
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd d : ℕ}
  {I : Fin 2 → Type} [∀ g, Fintype (I g)]

theorem Formalism.L2.FormalSeriesBounds.allStart_of_proj (Y : FBChart C V O dd) (p : PairData Y d I) (hP : ProjSt Y p) (g : Fin 2) (w : I g → C)
    (hw : ∀ c, V.Ge 0 (w c)) : ∃ L ∈ (Y.raw p).AllSet V g, ∀ c, L 1 (Sum.inl c) = w c := by sorry

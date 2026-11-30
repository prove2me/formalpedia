-- Prove2me | Theorems.hex_a8.hex_4d.Thm_Formalism_L2_FormalSeriesBounds_addCvFB_of
-- name    : Formalism.L2.FormalSeriesBounds.addCvFB_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T00:46:19.777559+00:00
-- url     : https://prove2.me/theorems/a84dd0c9-8fd1-4013-a6c2-f9fefa0076e3
-- title:
--   Formal Series Bounds: add Cv FB of
-- statement:
--   The Formal Series Bounds construction uses the add Cv FB of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieCartAdd.lean#L171-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieCartAdd.lean#L171-L236

import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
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
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C]

theorem Formalism.L2.FormalSeriesBounds.addCvFB_of
    (hG : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ)
      (Y : FBChart C V O dd), GermISt Y) : AddCvFBSt := by sorry

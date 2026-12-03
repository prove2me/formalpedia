-- Prove2me | Theorems.hex_93.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_projSelf_holds
-- name    : Formalism.L2.FormalSeriesBounds.projSelf_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:45:02.197734+00:00
-- url     : https://prove2.me/theorems/93ad0c47-d7b3-56f7-a6f0-f95ac6235bef
-- title:
--   Formal Series Bounds: proj Self holds
-- statement:
--   The Formal Series Bounds construction uses the proj Self holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieVals.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieVals.lean#L15-L16

import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Definitions.hex_46.hex_15.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsPack
import Definitions.hex_c3.hex_3d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieP_TCoord
import Definitions.hex_df.hex_b4.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieVals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]

theorem Formalism.L2.FormalSeriesBounds.projSelf_holds (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o)) : ProjSelfSt Y p := by sorry

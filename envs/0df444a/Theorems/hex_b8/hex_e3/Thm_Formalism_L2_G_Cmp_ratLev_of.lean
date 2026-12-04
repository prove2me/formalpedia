-- Prove2me | Theorems.hex_b8.hex_e3.Thm_Formalism_L2_G_Cmp_ratLev_of
-- name    : Formalism.L2.G.Cmp.ratLev_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:20:01.108508+00:00
-- url     : https://prove2.me/theorems/b8e33ce7-4179-5687-96b4-641b3f708444
-- title:
--   Cmp: rat Lev of
-- statement:
--   The Cmp construction uses the rat Lev of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MRatSpanOfE.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MRatSpanOfE.lean#L27-L33

import Definitions.hex_3c.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RatActGOf
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
import Definitions.hex_3a.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} (G : GAtP p) {E LL : Type} [Field E] [Field LL] (e : LL →+* G.Kf)
  (iw : ∀ v : Fin G.P.nV, E →+* G.P.Qq v) (t : ∀ v : Fin G.P.nV, Fin (G.P.n' v) → E →+* LL)

theorem Formalism.L2.G.Cmp.ratLev_of (hp : PosCompat G e iw t) (ha : ActE G iw) (hc : ChiRat G e) : RatLev G e := by sorry

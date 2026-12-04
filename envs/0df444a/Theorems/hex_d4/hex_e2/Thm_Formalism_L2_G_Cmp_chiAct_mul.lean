-- Prove2me | Theorems.hex_d4.hex_e2.Thm_Formalism_L2_G_Cmp_chiAct_mul
-- name    : Formalism.L2.G.Cmp.chiAct_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:34:40.08153+00:00
-- url     : https://prove2.me/theorems/d4e27734-7bd1-51c2-8a08-6091b76f56b4
-- title:
--   Cmp: chi Act mul
-- statement:
--   The Cmp construction uses the chi Act mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/HRatInvOfTriv.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/HRatInvOfTriv.lean#L21-L24

import Definitions.hex_82.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfWeak
import Definitions.hex_88.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_HRatInvOfTriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} (G : GAtP p) {LL : Type} [Field LL] (e : LL →+* G.Kf)

theorem Formalism.L2.G.Cmp.chiAct_mul (i : G.comp) (a b : (G.lev i).Γ) (ξ : G.P.Xsp) :
    ((G.lev i).χ (a * b) : G.O) • (G.lev i).actX (a * b) ξ =
      ((G.lev i).χ a : G.O) • (G.lev i).actX a (((G.lev i).χ b : G.O) • (G.lev i).actX b ξ) := by sorry

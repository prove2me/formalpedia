-- Prove2me | Theorems.hex_68.hex_0c.Thm_Formalism_L2_G_Model_lo_at
-- name    : Formalism.L2.G.Model.lo_at
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:16:10.573375+00:00
-- url     : https://prove2.me/theorems/680c82c2-ab32-5ebc-bff7-1e10515e3c15
-- title:
--   Model: lo at
-- statement:
--   The Model construction uses the lo at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LoBlockActComp.lean#L216-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LoBlockActComp.lean#L216-L277

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_6d.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LoBlockActComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems MvPolynomial Formalism.G0
variable {p : ℕ}

theorem Formalism.L2.G.Model.lo_at (G : GAtP p) (v : Fin G.P.nV) (t D : ℕ) (κ : ℝ) (cStar : ℕ)
    (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) (L : Lat G v) (hL : IsLattice (G.P.W v) L)
    (h : LPprimeAt (O := G.O) p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) t D κ cStar L) :
    LPprimeAt (O := G.O) p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) t D κ cStar
      (L.map (nt_phi (G.P.W v) A)) := by sorry

-- Prove2me | Theorems.hex_c0.hex_c7.Thm_Formalism_L2_G_Model_lo_Ntgt
-- name    : Formalism.L2.G.Model.lo_Ntgt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:32:21.663541+00:00
-- url     : https://prove2.me/theorems/c0c7ef4d-6f0a-4795-8707-f0942e5fb115
-- title:
--   Model: lo Ntgt
-- statement:
--   The Model construction uses the lo Ntgt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LoBlockActComp.lean#L165-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LoBlockActComp.lean#L165-L214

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

theorem Formalism.L2.G.Model.lo_Ntgt (G : GAtP p) (v : Fin G.P.nV) (tv : ℕ) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) (Lv : Lat G v)
    (hLv : IsLattice (G.P.W v) Lv) (φ : Module.Dual G.Kf (Vsp G.Kf (G.P.lam0 v)))
    (hφ : φ ∈ Ntgt (O := G.O) p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) tv
      (Lv.map (nt_phi (G.P.W v) A))) :
    (je_locV G v A).dualMap φ ∈
      Ntgt (O := G.O) p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) tv Lv := by sorry

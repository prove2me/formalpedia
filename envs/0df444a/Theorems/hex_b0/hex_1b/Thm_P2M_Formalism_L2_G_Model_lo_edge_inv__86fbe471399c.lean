-- Prove2me | Theorems.hex_b0.hex_1b.Thm_P2M_Formalism_L2_G_Model_lo_edge_inv__86fbe471399c
-- name    : P2M_Formalism_L2_G_Model_lo_edge_inv__86fbe471399c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:57:52.788051+00:00
-- url     : https://prove2.me/theorems/b01b6f3c-59c9-56dd-aef5-55691cec2ea7
-- title:
--   P2 M Formalism L2 G Model lo edge inv  86fbe471399c: P2 M Formalism L2 G Model lo edge inv  86fbe471399c
-- statement:
--   The P2 M Formalism L2 G Model lo edge inv  86fbe471399c construction uses the P2 M Formalism L2 G Model lo edge inv  86fbe471399c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LoBlockActComp.lean#L53-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LoBlockActComp.lean#L53-L67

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

theorem P2M_Formalism_L2_G_Model_lo_edge_inv__86fbe471399c (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) : lo_edge G v A (lo_edge G v A⁻¹ e) = e := by sorry

alias «Formalism».«L2».«G».«Model».«lo_edge_inv'» := P2M_Formalism_L2_G_Model_lo_edge_inv__86fbe471399c

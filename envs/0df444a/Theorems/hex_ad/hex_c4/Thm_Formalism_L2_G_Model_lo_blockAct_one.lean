-- Prove2me | Theorems.hex_ad.hex_c4.Thm_Formalism_L2_G_Model_lo_blockAct_one
-- name    : Formalism.L2.G.Model.lo_blockAct_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:26:51.896563+00:00
-- url     : https://prove2.me/theorems/adc43e81-70dc-5ee6-be5f-8804081e26d5
-- title:
--   Model: lo block Act one
-- statement:
--   The Model construction uses the lo block Act one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LoBlockActComp.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LoBlockActComp.lean#L19-L23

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

theorem Formalism.L2.G.Model.lo_blockAct_one (K : Type) [CommRing K] {S : Type} {k n : ℕ} :
    blockAct K (S := S) (k := k) (n := n) (fun _ => 1) = AlgHom.id K _ := by sorry

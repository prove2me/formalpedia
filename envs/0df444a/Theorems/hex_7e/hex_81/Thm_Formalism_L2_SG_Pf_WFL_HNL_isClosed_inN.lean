-- Prove2me | Theorems.hex_7e.hex_81.Thm_Formalism_L2_SG_Pf_WFL_HNL_isClosed_inN
-- name    : Formalism.L2.SG.Pf.WFL.HNL.isClosed_inN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:07.352577+00:00
-- url     : https://prove2.me/theorems/7e81753c-0f15-5cd9-8fb2-50388db159c2
-- title:
--   HNL: is Closed in N
-- statement:
--   The HNL construction uses the is Closed in N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WFLStepsLocHNProps.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WFLStepsLocHNProps.lean#L19-L23

import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf.WFL.HNL
variable {n r : ℕ} {ε : Fin n → Bool} {e : Fin r → Fin n → ℂ} {z : Fin n → ℂ}

theorem Formalism.L2.SG.Pf.WFL.HNL.isClosed_inN (ε : Fin n → Bool) (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) :
    IsClosed {g : Matrix (Fin n) (Fin n) ℂ | InN ε e z g} := by sorry

-- Prove2me | Theorems.hex_d0.hex_dc.Thm_Formalism_L2_SG_Pf_WFL_frameFix_isCompact
-- name    : Formalism.L2.SG.Pf.WFL.frameFix_isCompact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:35.060641+00:00
-- url     : https://prove2.me/theorems/d0dcaacf-4175-5609-8620-51418ea433b5
-- title:
--   WFL: frame Fix is Compact
-- statement:
--   The WFL construction uses the frame Fix is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WFLStepsLocHNProps.lean#L323-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WFLStepsLocHNProps.lean#L323-L375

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
open Formalism.L2.SG.Pf.WFL.HNL
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.WFL.frameFix_isCompact {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
    {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 z : Fin (2 * r + k + 1) → ℂ} {c : ℂ}
    (hF : IsFrameJ ε e f wf z0) (hz : z0 = c • z) :
    IsCompact {g : Formalism.REAL.UJ ε | (∀ a, uMat g *ᵥ e a = e a) ∧ (∀ a, uMat g *ᵥ f a = f a) ∧
      uMat g *ᵥ z = z} := by sorry

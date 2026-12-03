-- Prove2me | Theorems.hex_b8.hex_31.Thm_Formalism_L2_SG_Pf_WFL_HNL_uMat_inv_mul
-- name    : Formalism.L2.SG.Pf.WFL.HNL.uMat_inv_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:24:20.909593+00:00
-- url     : https://prove2.me/theorems/b831ca82-0140-514f-9bc1-7af73621ef36
-- title:
--   HNL: u Mat inv mul
-- statement:
--   The HNL construction uses the u Mat inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WFLStepsLocHNProps.lean#L127-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WFLStepsLocHNProps.lean#L127-L128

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

theorem Formalism.L2.SG.Pf.WFL.HNL.uMat_inv_mul (a : Formalism.REAL.UJ ε) : uMat a⁻¹ * uMat a = 1 := by sorry

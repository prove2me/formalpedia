-- Prove2me | Theorems.hex_9f.hex_98.Thm_Formalism_L2_SG_NonRelPf_nexp_sub
-- name    : Formalism.L2.SG.NonRelPf.nexp_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:18:42.921948+00:00
-- url     : https://prove2.me/theorems/9f98847d-d445-5bd5-8bfc-c3a2572af184
-- title:
--   Non Rel Pf: nexp sub
-- statement:
--   The Non Rel Pf construction uses the nexp sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/LiePowRPerp.lean#L191-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/LiePowRPerp.lean#L191-L194

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NonRelPf
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
attribute [local instance] qMod
variable {F : FlagG S r T} {Y : Module.End E S.V} (s : E)
variable {s}

theorem Formalism.L2.SG.NonRelPf.nexp_sub (hY : Y ∈ F.LieN) (x : S.V) :
    nexp Y s x - x = ∑ i ∈ Finset.Ico 1 (2 * r + 1), (algebraMap ℚ E (i.factorial : ℚ)⁻¹ * s ^ i) • (Y ^ i) x := by sorry

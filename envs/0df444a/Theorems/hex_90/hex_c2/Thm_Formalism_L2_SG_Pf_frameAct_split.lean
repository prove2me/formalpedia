-- Prove2me | Theorems.hex_90.hex_c2.Thm_Formalism_L2_SG_Pf_frameAct_split
-- name    : Formalism.L2.SG.Pf.frameAct_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:16:00.132837+00:00
-- url     : https://prove2.me/theorems/90c215d1-bd8b-4397-bfbb-981f85a468ba
-- title:
--   Pf: frame Act split
-- statement:
--   The Pf construction uses the frame Act split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L494-L497
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L494-L497

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}

theorem Formalism.L2.SG.Pf.frameAct_split (F : LFlag S r T) (ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)) (b : Fin (r + 1)) :
    frameAct (frame F) ξ b = (∑ i : Fin r, ((ξ (Fin.castSucc i) b : 𝓞 E) : E) • F.fl.e i) +
      ((ξ (Fin.last r) b : 𝓞 E) : E) • F.fl.z := by sorry

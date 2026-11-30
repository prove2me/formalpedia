-- Prove2me | Theorems.hex_4c.hex_7f.Thm_P2M_Formalism_L2_SG_Pf_localization_mono__4692a192cae6
-- name    : P2M_Formalism_L2_SG_Pf_localization_mono__4692a192cae6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:06:58.194933+00:00
-- url     : https://prove2.me/theorems/4c7f770b-4a17-50c0-bded-8be3e80952ce
-- title:
--   P2 M Formalism L2 SG Pf localization mono  4692a192cae6: P2 M Formalism L2 SG Pf localization mono  4692a192cae6
-- statement:
--   The P2 M Formalism L2 SG Pf localization mono  4692a192cae6 construction uses the P2 M Formalism L2 SG Pf localization mono  4692a192cae6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L645-L648
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L645-L648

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem P2M_Formalism_L2_SG_Pf_localization_mono__4692a192cae6 {P : Ideal (𝓞 E)} [P.IsPrime] {M N : Submodule (𝓞 E) S.V} (h : M ≤ N) :
    Formalism.HermitianLatticesTheory.localization₂ P M ≤ Formalism.HermitianLatticesTheory.localization₂ P N := by sorry

alias «Formalism».«L2».«SG».«Pf».«localization_mono'» := P2M_Formalism_L2_SG_Pf_localization_mono__4692a192cae6

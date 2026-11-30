-- Prove2me | Theorems.hex_97.hex_7b.Thm_P2M_Formalism_L2_SG_Pf_le_locP__117d4f548bbf
-- name    : P2M_Formalism_L2_SG_Pf_le_locP__117d4f548bbf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:06:20.588678+00:00
-- url     : https://prove2.me/theorems/977b7fb8-f63e-5b26-99a3-fe31bc7bddef
-- title:
--   P2 M Formalism L2 SG Pf le loc P  117d4f548bbf: P2 M Formalism L2 SG Pf le loc P  117d4f548bbf
-- statement:
--   The P2 M Formalism L2 SG Pf le loc P  117d4f548bbf construction uses the P2 M Formalism L2 SG Pf le loc P  117d4f548bbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L557-L558
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L557-L558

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

theorem P2M_Formalism_L2_SG_Pf_le_locP__117d4f548bbf (P : Ideal (𝓞 E)) [P.IsPrime] (M : Submodule (𝓞 E) S.V) : M ≤ Formalism.HermitianLatticesTheory.localization₂ P M := by sorry

alias «Formalism».«L2».«SG».«Pf».«le_locP'» := P2M_Formalism_L2_SG_Pf_le_locP__117d4f548bbf

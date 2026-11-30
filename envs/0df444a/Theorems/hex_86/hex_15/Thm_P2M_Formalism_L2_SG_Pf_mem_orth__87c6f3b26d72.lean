-- Prove2me | Theorems.hex_86.hex_15.Thm_P2M_Formalism_L2_SG_Pf_mem_orth__87c6f3b26d72
-- name    : P2M_Formalism_L2_SG_Pf_mem_orth__87c6f3b26d72
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:08:08.974106+00:00
-- url     : https://prove2.me/theorems/8615ed8e-f9d7-547b-8d77-bce15f01a165
-- title:
--   P2 M Formalism L2 SG Pf mem orth  87c6f3b26d72: P2 M Formalism L2 SG Pf mem orth  87c6f3b26d72
-- statement:
--   The P2 M Formalism L2 SG Pf mem orth  87c6f3b26d72 construction uses the P2 M Formalism L2 SG Pf mem orth  87c6f3b26d72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L472-L473
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L472-L473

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

theorem P2M_Formalism_L2_SG_Pf_mem_orth__87c6f3b26d72 (U : Submodule E S.V) (v : S.V) : v ∈ orth S U ↔ ∀ x ∈ U, S.hT x v = 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«mem_orth'» := P2M_Formalism_L2_SG_Pf_mem_orth__87c6f3b26d72

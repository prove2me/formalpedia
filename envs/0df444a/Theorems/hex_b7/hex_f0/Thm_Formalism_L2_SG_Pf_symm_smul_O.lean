-- Prove2me | Theorems.hex_b7.hex_f0.Thm_Formalism_L2_SG_Pf_symm_smul_O
-- name    : Formalism.L2.SG.Pf.symm_smul_O
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:40:42.844001+00:00
-- url     : https://prove2.me/theorems/b7f0d387-f4d7-5842-aeb3-4878828cc9ac
-- title:
--   Pf: symm smul O
-- statement:
--   The Pf construction uses the symm smul O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L22-L23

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
variable (β : S.V ≃ₗ[E] S.V)

theorem Formalism.L2.SG.Pf.symm_smul_O (s : 𝓞 E) (x : S.V) : β.symm (s • x) = s • β.symm x := by sorry

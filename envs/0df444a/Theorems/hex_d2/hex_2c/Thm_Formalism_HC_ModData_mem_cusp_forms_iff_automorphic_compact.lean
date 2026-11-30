-- Prove2me | Theorems.hex_d2.hex_2c.Thm_Formalism_HC_ModData_mem_cusp_forms_iff_automorphic_compact
-- name    : Formalism.HC.ModData.mem_cusp_forms_iff_automorphic_compact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:41:45.245531+00:00
-- url     : https://prove2.me/theorems/d22cf8c6-717e-5feb-ae98-dace042318fe
-- title:
--   Mod Data: mem cusp forms iff automorphic compact
-- statement:
--   The Mod Data construction uses the mem cusp forms iff automorphic compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/AnyFrame.lean#L140-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/AnyFrame.lean#L140-L151

import Definitions.hex_48.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfCharFrame
import Definitions.hex_c6.hex_2c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyFrame
import Theorems.hex_6d.hex_68.Thm_Formalism_HC_EvenData_mem_cusp_forms_iff_automorphic_compact
import Theorems.hex_58.hex_63.Thm_Formalism_HC_Frame_mem_cusp_forms_iff_automorphic_compact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits
attribute [instance] ModData.grp
open Formalism.HC.ModData
variable (D : ModData)

theorem Formalism.HC.ModData.mem_cusp_forms_iff_automorphic_compact (t : D.frame.A) : t ∈ D.frame.A0 ↔ D.xiA (D.frame.iota t) = 1 := by sorry

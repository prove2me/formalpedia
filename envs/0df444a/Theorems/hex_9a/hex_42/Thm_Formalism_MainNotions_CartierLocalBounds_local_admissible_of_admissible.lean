-- Prove2me | Theorems.hex_9a.hex_42.Thm_Formalism_MainNotions_CartierLocalBounds_local_admissible_of_admissible
-- name    : Formalism.MainNotions.CartierLocalBounds.local_admissible_of_admissible
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:23:02.409186+00:00
-- url     : https://prove2.me/theorems/9a421b68-7c58-5e6f-86eb-f3fdae7c17a5
-- title:
--   Cartier Local Bounds: local admissible of admissible
-- statement:
--   The Cartier Local Bounds construction uses the local admissible of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/CartierLocalBounds.lean#L580-L582
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/CartierLocalBounds.lean#L580-L582

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_76.hex_69.Def_Formalism_SharpRestriction_Divisibility_CartierLocalBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.CartierLocalBounds
open Formalism.BasicNotions
attribute [instance] LocD.instTt LocD.modTt
variable (D : Formalism.BasicNotions.D7) (X : DivX D) (Y : ModuliIntegralCharts.Prov D) (Lc : Loc D X Y)

theorem Formalism.MainNotions.CartierLocalBounds.local_admissible_of_admissible {D : Formalism.BasicNotions.D7} {X : DivX D} {Y : ModuliIntegralCharts.Prov D} {Lc : Loc D X Y} (hA : admitted D X Y Lc)
    (s : D.jet.Sit) (y : Lc.Pt s) : (Lc.loc s y).AdmLoc := by sorry

-- Prove2me | Theorems.hex_cf.hex_ed.Thm_UpperTheory_V_AlgebraTools_IsCplAt_flat
-- name    : UpperTheory.V.AlgebraTools.IsCplAt.flat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:13:48.224593+00:00
-- url     : https://prove2.me/theorems/cfed49e7-a8c9-4c44-9e87-c6e28d954877
-- title:
--   Is Cpl At: flat
-- statement:
--   The Is Cpl At construction uses the flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplFlat.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplFlat.lean#L8-L15

import Mathlib
import Definitions.hex_95.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IsCplAtSelf
import Definitions.hex_c1.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplUniq
import Definitions.hex_09.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplEx
import Definitions.hex_db.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.IsCplAt.flat :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (p : Ideal R) (B : Type) [CommRing B] [IsLocalRing B] [Algebra R B], IsCplAt R p B → Module.Flat R B := by sorry

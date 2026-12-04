-- Prove2me | Theorems.hex_a7.hex_36.Thm_P2M_Formalism_Per6_Loc2_map_mk__be6840e1db8c
-- name    : P2M_Formalism_Per6_Loc2_map_mk__be6840e1db8c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:12:16.212332+00:00
-- url     : https://prove2.me/theorems/a73637fe-868a-5d07-9a6e-1b533c436a80
-- title:
--   P2 M Formalism Per6 Loc2 map mk  be6840e1db8c: P2 M Formalism Per6 Loc2 map mk  be6840e1db8c
-- statement:
--   The P2 M Formalism Per6 Loc2 map mk  be6840e1db8c construction uses the P2 M Formalism Per6 Loc2 map mk  be6840e1db8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/InstCommRingBcris.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/InstCommRingBcris.lean#L60-L62

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.Per6
open GroundTheory.PAdicHodge
variable {A : Type} [CommRing A] (a t : A)
variable {a t}

theorem P2M_Formalism_Per6_Loc2_map_mk__be6840e1db8c (f : A →+* A) (ha : f a = a) (c : A) (hc : IsUnit (Loc2.mk₀ a t c))
    (ht : f t = c * t) (x : A) : Loc2.map f ha c hc ht (Loc2.mk₀ a t x) = Loc2.mk₀ a t (f x) := by sorry

alias «Formalism».«Per6».«Loc2».«map_mk₀» := P2M_Formalism_Per6_Loc2_map_mk__be6840e1db8c

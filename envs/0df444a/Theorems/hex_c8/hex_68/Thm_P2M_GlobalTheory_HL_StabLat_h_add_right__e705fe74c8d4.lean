-- Prove2me | Theorems.hex_c8.hex_68.Thm_P2M_GlobalTheory_HL_StabLat_h_add_right__e705fe74c8d4
-- name    : P2M_GlobalTheory_HL_StabLat_h_add_right__e705fe74c8d4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:24:16.986645+00:00
-- url     : https://prove2.me/theorems/c8687c6d-bc87-4c66-86a2-ed70c0b916cf
-- title:
--   P2 M Global Theory HL Stab Lat h add right  e705fe74c8d4: P2 M Global Theory HL Stab Lat h add right  e705fe74c8d4
-- statement:
--   The P2 M Global Theory HL Stab Lat h add right  e705fe74c8d4 construction uses the P2 M Global Theory HL Stab Lat h add right  e705fe74c8d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DatumStabilizerPreservesTermLatticeGoodPlace.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DatumStabilizerPreservesTermLatticeGoodPlace.lean#L63-L64

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Definitions.hex_46.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DatumStabilizerPreservesTermLatticeGoodPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.StabLat
open Formalism.MainNotions.S.LocNG Formalism.MainNotions.KappaEndpoints Formalism.MainNotions.BridgeLemma
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
variable {P : FPair H r}

theorem P2M_GlobalTheory_HL_StabLat_h_add_right__e705fe74c8d4 (k u y : V) : H.h k (u + y) = H.h k u + H.h k y := by sorry

alias «GlobalTheory».«HL».«StabLat».«h_add_right'» := P2M_GlobalTheory_HL_StabLat_h_add_right__e705fe74c8d4

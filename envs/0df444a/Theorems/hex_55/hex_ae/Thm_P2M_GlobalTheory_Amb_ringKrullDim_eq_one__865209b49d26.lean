-- Prove2me | Theorems.hex_55.hex_ae.Thm_P2M_GlobalTheory_Amb_ringKrullDim_eq_one__865209b49d26
-- name    : P2M_GlobalTheory_Amb_ringKrullDim_eq_one__865209b49d26
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:45:01.416099+00:00
-- url     : https://prove2.me/theorems/55aee2b6-abec-5dd9-88dc-fcfb960e52b9
-- title:
--   P2 M Global Theory Amb ring Krull Dim eq one  865209b49d26: P2 M Global Theory Amb ring Krull Dim eq one  865209b49d26
-- statement:
--   The P2 M Global Theory Amb ring Krull Dim eq one  865209b49d26 construction uses the P2 M Global Theory Amb ring Krull Dim eq one  865209b49d26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyCons.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyCons.lean#L15-L26

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
import Definitions.hex_93.hex_4a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyCons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Amb
variable {k : Type} [CommRing k]

theorem P2M_GlobalTheory_Amb_ringKrullDim_eq_one__865209b49d26 [IsDomain k] [CharZero k] (hf : Module.Finite ℤ k) : ringKrullDim k = 1 := by sorry

alias «GlobalTheory».«Amb».«ringKrullDim_eq_one'» := P2M_GlobalTheory_Amb_ringKrullDim_eq_one__865209b49d26

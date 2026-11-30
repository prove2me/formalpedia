-- Prove2me | Theorems.hex_a1.hex_d7.Thm_GlobalTheory_ParabolicCoord_isCompact_coord_preimage
-- name    : GlobalTheory.ParabolicCoord.isCompact_coord_preimage
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:46:57.812272+00:00
-- url     : https://prove2.me/theorems/a1d7962b-447e-5f22-bd0e-4b02b827a979
-- title:
--   Parabolic Coord: is Compact coord preimage
-- statement:
--   The Parabolic Coord construction uses the is Compact coord preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientFubini.lean#L22-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientFubini.lean#L22-L94

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_de.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal Pointwise
open GlobalTheory GlobalTheory.ParabolicCoord

theorem GlobalTheory.ParabolicCoord.isCompact_coord_preimage {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
    [SecondCountableTopology T] [T2Space T]
    (Q : Subgroup G) (m : T →* G) (hQ : IsClosed (Q : Set G)) (hm : Continuous m)
    (hinj : ∀ t, m t ∈ Q → t = 1) (hP : IsClosed {x : G | ∃ q ∈ Q, ∃ t, x = q * m t})
    (D : Set G) (hD : IsCompact D) :
    IsCompact {p : T × Q | (p.2 : G) * (m p.1)⁻¹ ∈ D} := by sorry

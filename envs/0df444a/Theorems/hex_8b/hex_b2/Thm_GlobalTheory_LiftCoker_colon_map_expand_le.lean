-- Prove2me | Theorems.hex_8b.hex_b2.Thm_GlobalTheory_LiftCoker_colon_map_expand_le
-- name    : GlobalTheory.LiftCoker.colon_map_expand_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:27:07.836638+00:00
-- url     : https://prove2.me/theorems/8bb26a00-cc39-548a-981f-cdccfc470bed
-- title:
--   Lift Coker: colon map expand le
-- statement:
--   The Lift Coker construction uses the colon map expand le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ColonIdealMapExpandLeFrobenius.lean#L9-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ColonIdealMapExpandLeFrobenius.lean#L9-L50

import Mathlib
import Definitions.hex_06.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMemA
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_c3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesExistsUniqueDecompOverFrobeniusLikeEnStatement
import Definitions.hex_ab.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColonIdealMapExpandLeFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix GlobalTheory.LiftCoker
open GlobalTheory GlobalTheory.LiftCoker

theorem GlobalTheory.LiftCoker.colon_map_expand_le : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
    [IsUnitBall O K] (l : ℕ) [Fact l.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] (G : Matrix κ ι K⟦X⟧),
    (colon O K G).map (PowerSeries.expand l (Fact.out : l.Prime).ne_zero) ≤ colon O K (G.map (frob K l)) := by sorry

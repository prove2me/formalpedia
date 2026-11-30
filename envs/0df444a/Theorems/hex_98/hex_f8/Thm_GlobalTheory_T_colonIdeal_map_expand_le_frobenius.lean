-- Prove2me | Theorems.hex_98.hex_f8.Thm_GlobalTheory_T_colonIdeal_map_expand_le_frobenius
-- name    : GlobalTheory.T.colonIdeal_map_expand_le_frobenius
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:19:26.359147+00:00
-- url     : https://prove2.me/theorems/98f81381-8694-514a-9297-01ec456c972c
-- title:
--   T: colon Ideal map expand le frobenius
-- statement:
--   The T construction uses the colon Ideal map expand le frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ColonIdealMapExpandLeFrobeniusStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ColonIdealMapExpandLeFrobeniusStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ab.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColonIdealMapExpandLeFrobenius
import Definitions.hex_06.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMemA
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_c3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesExistsUniqueDecompOverFrobeniusLikeEnStatement
import Definitions.hex_05.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColonIdealMapExpandLeFrobeniusStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix GlobalTheory.LiftCoker
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.colonIdeal_map_expand_le_frobenius : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l : ℕ) [Fact l.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] (G : Matrix κ ι K⟦X⟧), (colon O K G).map (PowerSeries.expand l (Fact.out : l.Prime).ne_zero) ≤ colon O K (G.map (frob K l)) := by sorry

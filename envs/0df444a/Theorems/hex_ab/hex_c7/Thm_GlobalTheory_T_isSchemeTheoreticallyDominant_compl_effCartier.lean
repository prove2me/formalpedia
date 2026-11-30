-- Prove2me | Theorems.hex_ab.hex_c7.Thm_GlobalTheory_T_isSchemeTheoreticallyDominant_compl_effCartier
-- name    : GlobalTheory.T.isSchemeTheoreticallyDominant_compl_effCartier
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:58:24.591943+00:00
-- url     : https://prove2.me/theorems/abc79c98-1fbd-5937-855c-9bb2708159c4
-- title:
--   T: is Scheme Theoretically Dominant compl eff Cartier
-- statement:
--   The T construction uses the is Scheme Theoretically Dominant compl eff Cartier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSchemeTheoreticallyDominantComplEffCartierStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSchemeTheoreticallyDominantComplEffCartierStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSchemeTheoreticallyDominantComplEffCartier
import Mathlib
import Definitions.hex_25.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratesAlong
import Definitions.hex_55.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSchemeTheoreticallyDominantComplEffCartierStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.ProjBlowup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isSchemeTheoreticallyDominant_compl_effCartier : ∀ (W : Scheme.{0}) (I : W.IdealSheafData), FinalTheorems.EffCartier I → IsSchemeTheoreticallyDominant (Scheme.Opens.ι (X := W) I.support.compl) := by sorry

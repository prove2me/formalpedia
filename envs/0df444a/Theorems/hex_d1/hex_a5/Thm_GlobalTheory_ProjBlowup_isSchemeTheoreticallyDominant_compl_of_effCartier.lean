-- Prove2me | Theorems.hex_d1.hex_a5.Thm_GlobalTheory_ProjBlowup_isSchemeTheoreticallyDominant_compl_of_effCartier
-- name    : GlobalTheory.ProjBlowup.isSchemeTheoreticallyDominant_compl_of_effCartier
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:24:25.232204+00:00
-- url     : https://prove2.me/theorems/d1a5ac55-72c5-5367-a24e-07306bf5d76d
-- title:
--   Proj Blowup: is Scheme Theoretically Dominant compl of eff Cartier
-- statement:
--   The Proj Blowup construction uses the is Scheme Theoretically Dominant compl of eff Cartier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSchemeTheoreticallyDominantComplEffCartier.lean#L7-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSchemeTheoreticallyDominantComplEffCartier.lean#L7-L36

import Mathlib
import Definitions.hex_25.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratesAlong
import Definitions.hex_6e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSchemeTheoreticallyDominantComplEffCartier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.ProjBlowup
open GlobalTheory GlobalTheory.ProjBlowup

theorem GlobalTheory.ProjBlowup.isSchemeTheoreticallyDominant_compl_of_effCartier :
    ∀ (W : Scheme.{0}) (I : W.IdealSheafData), FinalTheorems.EffCartier I →
      IsSchemeTheoreticallyDominant (Scheme.Opens.ι (X := W) I.support.compl) := by sorry

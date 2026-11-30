-- Prove2me | Theorems.hex_9d.hex_8e.Thm_GlobalTheory_CompactDualExists_image_expU
-- name    : GlobalTheory.CompactDualExists.image_expU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:12:18.833173+00:00
-- url     : https://prove2.me/theorems/9d8e632b-2613-5718-b53b-7e371b7ab34c
-- title:
--   Compact Dual Exists: image exp U
-- statement:
--   The Compact Dual Exists construction uses the image exp U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonemptyCompactDualHaar.lean#L172-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonemptyCompactDualHaar.lean#L172-L180

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_4c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPosFiniteDensityOfAlmostTranslationInvaria
import Definitions.hex_9e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateChartBallDistortion
import Definitions.hex_56.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReImMapSurjective
import Definitions.hex_2b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactSpaceUpqTZeroRight
import Definitions.hex_7e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpBallUMemNhds
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompactDualExists

theorem GlobalTheory.CompactDualExists.image_expU {P Q : ℕ} (S : Set (lieU P Q)) :
    expU '' S = {g : UpqT P Q | ∃ X ∈ S, UpqT.mat g =
      NormedSpace.exp (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ)} := by sorry

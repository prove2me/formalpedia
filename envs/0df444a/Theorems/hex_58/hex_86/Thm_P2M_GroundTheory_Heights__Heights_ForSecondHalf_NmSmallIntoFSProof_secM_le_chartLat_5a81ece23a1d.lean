-- Prove2me | Theorems.hex_58.hex_86.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_secM_le_chartLat_5a81ece23a1d
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_secM_le_chartLat_5a81ece23a1d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:52.521014+00:00
-- url     : https://prove2.me/theorems/58862660-a382-5fb2-b040-3a2ca34b7275
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof sec M le chart Lat 5a81ece23a1d: P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof sec M le chart Lat
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof sec M le chart Lat 5a81ece23a1d construction uses the P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof sec M le chart Lat 5a81ece23a1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PNmSmallIntoFS.lean#L45-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PNmSmallIntoFS.lean#L45-L54

import Mathlib
import Definitions.hex_29.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StNmSmallIntoFS
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Definitions.hex_4e.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricMaxComparison
import Definitions.hex_a0.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PNmSmallIntoFS
import Theorems.hex_f4.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_secM_le_chartLat_53806c707f73

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.ForSecondHalf.NmSmallIntoFSProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_secM_le_chartLat_5a81ece23a1d (y : (Σ k, ι k) → Ω) (n : ℕ) : secM y (fun _ => n) ≤ chartLat y (fun _ => 1) n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«NmSmallIntoFSProof».«secM_le_chartLat» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_secM_le_chartLat_5a81ece23a1d

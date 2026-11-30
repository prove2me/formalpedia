-- Prove2me | Theorems.hex_59.hex_88.Thm_GlobalTheory_BesselPsi_hpk_unit
-- name    : GlobalTheory.BesselPsi.hpk_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:43:11.518281+00:00
-- url     : https://prove2.me/theorems/5988a756-16ba-4dcf-aca5-43a30a6d61a3
-- title:
--   Bessel Psi: hpk unit
-- statement:
--   The Bessel Psi construction uses the hpk unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselCharacterUnipotentRadicalProperties.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselCharacterUnipotentRadicalProperties.lean#L14-L15

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_74.hex_9c.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnipotentEquivHolds
import Definitions.hex_67.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.BesselPsi
open Formalism.QuantumDeterminants

theorem GlobalTheory.BesselPsi.hpk_unit (k r : ℕ) : IsUnit (Hpk k r).det := by sorry

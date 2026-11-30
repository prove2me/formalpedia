-- Prove2me | Theorems.hex_52.hex_9c.Thm_GlobalTheory_BesselPhi_isUnit_det_of_mem
-- name    : GlobalTheory.BesselPhi.isUnit_det_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:29:44.753485+00:00
-- url     : https://prove2.me/theorems/529ca728-79ae-53c2-af25-2ec9b30bcbcc
-- title:
--   Bessel Phi: is Unit det of mem
-- statement:
--   The Bessel Phi construction uses the is Unit det of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselFormalDegreeIdentity.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselFormalDegreeIdentity.lean#L21-L25

import Mathlib
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_b2.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_HpkMulMulHpkApply
import Definitions.hex_79.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFormalDegreeIdentity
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
open GlobalTheory GlobalTheory.BesselPhi

theorem GlobalTheory.BesselPhi.isUnit_det_of_mem {k r : ℕ} {g : Mx k r} (hg : g ∈ GG k r) : IsUnit g.det := by sorry

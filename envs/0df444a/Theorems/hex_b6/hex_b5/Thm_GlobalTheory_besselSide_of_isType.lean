-- Prove2me | Theorems.hex_b6.hex_b5.Thm_GlobalTheory_besselSide_of_isType
-- name    : GlobalTheory.besselSide_of_isType
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:14:55.472193+00:00
-- url     : https://prove2.me/theorems/b6b5e071-ae0c-5683-b148-3ec91efedf1b
-- title:
--   Global Theory: bessel Side of is Type
-- statement:
--   The Global Theory construction uses the bessel Side of is Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselDatumBothSidesAreSides.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselDatumBothSidesAreSides.lean#L13-L23

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotentStatement
import Definitions.hex_db.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHarishChandraParamOfTypeOfUnitaryWStatement
import Definitions.hex_91.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsQuotientMeasureBesselPeriodSubgroupUnitaryStatement
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselDatumBothSidesAreSides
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
open GlobalTheory

theorem GlobalTheory.besselSide_of_isType (k r : ℕ) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    (u : ℕ → ℝ) (μW μN μG : Measure (Formalism.QuantumDeterminants.Mt k r)) (hk : 1 ≤ k) (hz : Formalism.QuantumDeterminants.inWb k r z)
    (hT : 0 < Formalism.QuantumDeterminants.Tz k r z) (hW : B.IsHaarOn (Formalism.QuantumDeterminants.UWset k r z) μW)
    (hN : B.IsHaarOn (Formalism.QuantumDeterminants.Nset k r) μN) (hG : B.IsHaarOn (GG k r) μG) (hπ : Q.IsType k r z π u) :
    ∃ νq, SideG k r z π u μW μN μG νq := by sorry

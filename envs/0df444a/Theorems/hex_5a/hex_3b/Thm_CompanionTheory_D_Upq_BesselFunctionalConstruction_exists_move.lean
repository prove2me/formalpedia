-- Prove2me | Theorems.hex_5a.hex_3b.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_exists_move
-- name    : CompanionTheory.D.Upq.BesselFunctionalConstruction.exists_move
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:16:41.781433+00:00
-- url     : https://prove2.me/theorems/5a3bb0f9-8541-5a05-ac78-f5b9d4f9fa5a
-- title:
--   Bessel Functional Construction: exists move
-- statement:
--   The Bessel Functional Construction construction uses the exists move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/FinalC.lean#L19-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/FinalC.lean#L19-L47

import Definitions.hex_16.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_TorusMovesCharacter
import Definitions.hex_76.hex_e8.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_DDFormC
import Definitions.hex_17.hex_1c.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_AtFormC
import Definitions.hex_34.hex_9e.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_AtFormAdmC
import Definitions.hex_35.hex_cf.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_JacquetFunctionalNormalization
import Definitions.hex_6d.hex_35.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_ModExists
import Definitions.hex_9a.hex_a8.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_FinalC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.BesselFunctionalConstruction
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.S3dx6
variable {k r : ℕ}

theorem CompanionTheory.D.Upq.BesselFunctionalConstruction.exists_move {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {c : ℂ} (hc : c ≠ 0) :
    ∃ b ∈ UH (Hpk k r), (∀ h ∈ UWset k r z, b * h = h * b) ∧ ∀ m ∈ Nset k r,
      b * m * b⁻¹ ∈ Nset k r ∧ b⁻¹ * m * b ∈ Nset k r ∧
        psi k r z cStd (b * m * b⁻¹) = psi k r z c m := by sorry

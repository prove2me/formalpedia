-- Prove2me | Theorems.hex_6e.hex_5f.Thm_P2M_PositivityTheory_UnitaryDecomposition_DecB_cay_mem__f7b927b0657e
-- name    : P2M_PositivityTheory_UnitaryDecomposition_DecB_cay_mem__f7b927b0657e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T17:38:05.80961+00:00
-- url     : https://prove2.me/theorems/6e5f7f96-2187-5480-ab5a-3592045caed6
-- title:
--   P2 M Positivity Theory Unitary Decomposition Dec B cay mem  f7b927b0657e: P2 M Positivity Theory Unitary Decomposition Dec B cay mem  f7b927b0657e
-- statement:
--   The P2 M Positivity Theory Unitary Decomposition Dec B cay mem  f7b927b0657e construction uses the P2 M Positivity Theory Unitary Decomposition Dec B cay mem  f7b927b0657e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/ExtensionFixesSmoothVectors.lean#L108-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/ExtensionFixesSmoothVectors.lean#L108-L117

import Definitions.hex_a8.hex_aa.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_CasApply
import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_c0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothVectorsComplexDerivedActionCayleyTransport
import Definitions.hex_4f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionExpandMatrixUnitsStatement
import Definitions.hex_12.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasimirDiagonalSum
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_aa.hex_fd.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_ExtensionFixesSmoothVectors
import Theorems.hex_f9.hex_3f.Thm_GlobalTheory_T_CasimirDiagonalSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace Classical
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.DecB
open CompanionTheory.Zuck PositivityTheory.UnitaryDecomposition.DecA BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (IsHCParam IsCayleyU)
open Formalism.REAL (Jm UJ)
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}

theorem P2M_PositivityTheory_UnitaryDecomposition_DecB_cay_mem__f7b927b0657e {P : Mx k r} (hP : IsCayleyU k r ε P) {g : Mx k r} (hg : g ∈ GG k r) :
    (P * g * P⁻¹)ᴴ * Jm ε * (P * g * P⁻¹) = Jm ε := by sorry

alias «PositivityTheory».«UnitaryDecomposition».«DecB».«cay_mem'» := P2M_PositivityTheory_UnitaryDecomposition_DecB_cay_mem__f7b927b0657e

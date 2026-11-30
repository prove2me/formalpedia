-- Prove2me | Theorems.hex_6a.hex_ca.Thm_PositivityTheory_UnitaryDecomposition_DecB_cas_dn
-- name    : PositivityTheory.UnitaryDecomposition.DecB.cas_dn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T17:39:03.229031+00:00
-- url     : https://prove2.me/theorems/6aca3e4e-cc12-5704-a3a8-197b76233f57
-- title:
--   Dec B: cas dn
-- statement:
--   The Dec B construction uses the cas dn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/UnitaryDecompositionExists.lean#L16-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/UnitaryDecompositionExists.lean#L16-L43

import Definitions.hex_aa.hex_fd.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_ExtensionFixesSmoothVectors
import Definitions.hex_71.hex_7b.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_UnitaryDecompositionExists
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

theorem PositivityTheory.UnitaryDecomposition.DecB.cas_dn {μ : Fin (2 * r + k + 1) → ℝ} {U : URep k r} (hU : U.R.IsDS ε μ) {P : Mx k r} (hP : IsCayleyU k r ε P)
    (x : M (vr k r true, U)) : casT ε (fun g => U.R.σ (P⁻¹ * g * P)) (dn U P x) = dn U P (kOp U x) := by sorry

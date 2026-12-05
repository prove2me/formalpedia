-- Prove2me | Theorems.hex_7a.hex_63.Thm_PositivityTheory_PfEss_exists_unitary_central_twist
-- name    : PositivityTheory.PfEss.exists_unitary_central_twist
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:26:26.866395+00:00
-- url     : https://prove2.me/theorems/7a631330-7d9f-577b-b300-e6ca89755cc6
-- title:
--   Pf Ess: exists unitary central twist
-- statement:
--   The Pf Ess construction uses the exists unitary central twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/Development.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/Development.lean#L18-L21

import Mathlib
import Definitions.hex_07.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_TempProdUsedOf
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_db.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentOfTwistedSquareIntegrable
import Definitions.hex_31.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_ExistsUnitaryCentralTwist
import Definitions.hex_70.hex_84.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_Development
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_61.hex_5d.Thm_PositivityTheory_PfEss_H2_exists_unitary_central_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL
open PositivityTheory PositivityTheory.PfEss

theorem PositivityTheory.PfEss.exists_unitary_central_twist (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (y : IrrGL k), ∃ (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ),
      ∀ (t : kˣ) (c : ℂ), Zl.ScalarBy (y.tw χ hχ) t c → ‖c‖ = 1 := by sorry

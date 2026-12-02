-- Prove2me | Theorems.hex_63.hex_65.Thm_CrystallineSemistableComparison_Pb_jacSpan_le
-- name    : CrystallineSemistableComparison.Pb.jacSpan_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:44:18.450443+00:00
-- url     : https://prove2.me/theorems/63657c8a-d784-56bc-b8cc-11a01903e0ed
-- title:
--   Pb: jac Span le
-- statement:
--   The Pb construction uses the jac Span le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/JacSpanLe.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/JacSpanLe.lean#L36-L39

import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_6b.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousRatioIsUnitStatement
import Definitions.hex_cb.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousRatioCocycleStatement
import Definitions.hex_e9.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalRestrictSectionStatement
import Definitions.hex_08.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictAppLECompatStatement
import Definitions.hex_77.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacobianSpanLeSubalgebraStatement
import Definitions.hex_61.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_JacSpanLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb

theorem CrystallineSemistableComparison.Pb.jacSpan_le : ∀ {K : Type} [Field K] {X : Scheme.{0}} {V W : X.Opens} (h : V ≤ W) [Algebra K Γ(X, V)]
    (B : Subalgebra K Γ(X, V)), (B : Set Γ(X, V)) = Set.range (rs h) →
    ∀ {d m : ℕ} (D : Fin d → Derivation K Γ(X, V) Γ(X, V)) (κ : Fin m → Fin d),
    jacSpan h (RingHom.id _) (fun k => D k) κ ≤ jacS B D κ := by sorry

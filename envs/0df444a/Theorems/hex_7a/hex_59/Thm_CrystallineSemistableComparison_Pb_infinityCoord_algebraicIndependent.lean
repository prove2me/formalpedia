-- Prove2me | Theorems.hex_7a.hex_59.Thm_CrystallineSemistableComparison_Pb_infinityCoord_algebraicIndependent
-- name    : CrystallineSemistableComparison.Pb.infinityCoord_algebraicIndependent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:26:18.792503+00:00
-- url     : https://prove2.me/theorems/7a590a6c-776d-50f7-9544-135904081353
-- title:
--   Pb: infinity Coord algebraic Independent
-- statement:
--   The Pb construction uses the infinity Coord algebraic Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/InfinityCoordAlgebraicIndependent.lean#L169-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/InfinityCoordAlgebraicIndependent.lean#L169-L224

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_c1.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_InfinityCoordAlgebraicIndependent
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
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}

theorem CrystallineSemistableComparison.Pb.infinityCoord_algebraicIndependent (t : Fin (n + 1) → Rˣ) (ht : AlgebraicIndependent K fun k => (t k : R)) :
    Function.Injective (MvPolynomial.aeval fun k => (u0 t k : R) : MvPolynomial (Fin (n + 1)) K →ₐ[K] R) := by sorry

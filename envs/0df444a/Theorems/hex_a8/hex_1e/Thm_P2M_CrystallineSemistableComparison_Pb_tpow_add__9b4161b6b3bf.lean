-- Prove2me | Theorems.hex_a8.hex_1e.Thm_P2M_CrystallineSemistableComparison_Pb_tpow_add__9b4161b6b3bf
-- name    : P2M_CrystallineSemistableComparison_Pb_tpow_add__9b4161b6b3bf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:26:15.373128+00:00
-- url     : https://prove2.me/theorems/a81e53e7-de3b-5d03-b75e-5dde6d4c0412
-- title:
--   P2 M Crystalline Semistable Comparison Pb tpow add  9b4161b6b3bf: P2 M Crystalline Semistable Comparison Pb tpow add  9b4161b6b3bf
-- statement:
--   The P2 M Crystalline Semistable Comparison Pb tpow add  9b4161b6b3bf construction uses the P2 M Crystalline Semistable Comparison Pb tpow add  9b4161b6b3bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/InfinityCoordAlgebraicIndependent.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/InfinityCoordAlgebraicIndependent.lean#L84-L85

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

theorem P2M_CrystallineSemistableComparison_Pb_tpow_add__9b4161b6b3bf {d : ℕ} (t : Fin d → Rˣ) (m m' : Fin d → ℤ) : tpow t (m + m') = tpow t m * tpow t m' := by sorry

alias «CrystallineSemistableComparison».«Pb».«tpow_add'» := P2M_CrystallineSemistableComparison_Pb_tpow_add__9b4161b6b3bf

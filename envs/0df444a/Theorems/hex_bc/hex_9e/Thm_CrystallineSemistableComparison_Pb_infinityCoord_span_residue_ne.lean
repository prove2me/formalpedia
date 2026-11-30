-- Prove2me | Theorems.hex_bc.hex_9e.Thm_CrystallineSemistableComparison_Pb_infinityCoord_span_residue_ne
-- name    : CrystallineSemistableComparison.Pb.infinityCoord_span_residue_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:55.276847+00:00
-- url     : https://prove2.me/theorems/bc9e2126-4bed-5cfb-ad15-cc3f8b9b4047
-- title:
--   Pb: infinity Coord span residue ne
-- statement:
--   The Pb construction uses the infinity Coord span residue ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/InfinityCoordAlgebraicIndependent.lean#L321-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/InfinityCoordAlgebraicIndependent.lean#L321-L328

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

theorem CrystallineSemistableComparison.Pb.infinityCoord_span_residue_ne (t : Fin (n + 1) → Rˣ) :
    ∀ a ∈ torusS K t (Finset.univ.erase 0), (((t 0)⁻¹ : Rˣ) : R) ^ (n + 2) * a ∈
      Submodule.span K (tpow t '' {m | m ≠ fun _ => -1}) := by sorry

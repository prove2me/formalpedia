-- Prove2me | Theorems.hex_5b.hex_13.Thm_GlobalTheory_LoopC_RowGlue_StarStable_mem_inv
-- name    : GlobalTheory.LoopC.RowGlue.StarStable.mem_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:48:39.405173+00:00
-- url     : https://prove2.me/theorems/5b13b1fc-6dc6-53ad-a74d-a3a90a74c9a3
-- title:
--   Star Stable: mem inv
-- statement:
--   The Star Stable construction uses the mem inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitRowLatticeMiddleIffGluedLattice.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitRowLatticeMiddleIffGluedLattice.lean#L48-L53

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem GlobalTheory.LoopC.RowGlue.StarStable.mem_inv {I : FractionalIdeal (𝓞 K)⁰ K} (h0 : I ≠ 0) (hI : StarStable I) (x : K) :
    x ∈ I⁻¹ ↔ ∀ y ∈ I, star y * x ∈ (1 : Submodule (𝓞 K) K) := by sorry

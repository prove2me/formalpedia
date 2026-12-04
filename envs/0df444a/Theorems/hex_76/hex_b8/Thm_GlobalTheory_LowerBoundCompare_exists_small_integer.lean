-- Prove2me | Theorems.hex_76.hex_b8.Thm_GlobalTheory_LowerBoundCompare_exists_small_integer
-- name    : GlobalTheory.LowerBoundCompare.exists_small_integer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:47:15.090577+00:00
-- url     : https://prove2.me/theorems/76b83b98-f7f0-55ab-8a6e-9339bf735b7b
-- title:
--   Lower Bound Compare: exists small integer
-- statement:
--   The Lower Bound Compare construction uses the exists small integer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotRestrDensityRescale.lean#L215-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotRestrDensityRescale.lean#L215-L222

import Mathlib
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_a3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FrameNormRestrictedDensity
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotRestrDensityRescale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LowerBoundCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity
variable {D : D7} {T : Core D}
variable {j : ℕ}

theorem GlobalTheory.LowerBoundCompare.exists_small_integer (K : Type) [Field K] [NumberField K] (v w : InfinitePlace K) (hvw : w ≠ v) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ‖w.embedding (a : K)‖ < 1 := by sorry

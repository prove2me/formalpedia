-- Prove2me | Theorems.hex_b0.hex_b8.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_coords
-- name    : GlobalTheory.LoopC.RowGlue.IsHypFrame.coords
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:18:05.208895+00:00
-- url     : https://prove2.me/theorems/b0b8dc1a-4316-5876-b46e-7b41f3d90115
-- title:
--   Is Hyp Frame: coords
-- statement:
--   The Is Hyp Frame construction uses the coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitRowLatticeMiddleIffGluedLattice.lean#L128-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitRowLatticeMiddleIffGluedLattice.lean#L128-L138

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
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {r : ℕ}
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {e f : Fin r → V}
omit [NumberField K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem GlobalTheory.LoopC.RowGlue.IsHypFrame.coords (H : IsHypFrame h e f) (c d : Fin r → K) {w : V} (hw : Mid h e f w) :
    (∀ a, h (f a) (∑ b, c b • e b + w + ∑ b, d b • f b) = c a) ∧
    (∀ a, h (e a) (∑ b, c b • e b + w + ∑ b, d b • f b) = d a) ∧
    mid h e f (∑ b, c b • e b + w + ∑ b, d b • f b) = w := by sorry

-- Prove2me | Theorems.hex_96.hex_c4.Thm_PositivityTheory_KB_AffineStabilizerVanishing_ev_fadd1
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.ev_fadd1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:18:50.565293+00:00
-- url     : https://prove2.me/theorems/96c4ec45-e841-5caf-8ab3-6a589e1e8475
-- title:
--   Affine Stabilizer Vanishing: ev fadd1
-- statement:
--   The Affine Stabilizer Vanishing construction uses the ev fadd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/Assemble.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/Assemble.lean#L37-L41

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_f3.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_Assemble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {G H Y : Type} [Group G] [Group H] [MulAction H Y]

theorem PositivityTheory.KB.AffineStabilizerVanishing.ev_fadd1 (ρ : G →* H) {m : ℕ} (F F' : (Fin (m + 1) → Y) → ℝ) (y : Y) (z : Chn G m) :
    ev ρ (F + F') y z = ev ρ F y z + ev ρ F' y z := by sorry

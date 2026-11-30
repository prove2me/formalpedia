-- Prove2me | Theorems.hex_79.hex_74.Thm_PositivityTheory_KB_AffineStabilizerVanishing_ev_cmap
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.ev_cmap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:59:58.413829+00:00
-- url     : https://prove2.me/theorems/7974df85-96ee-56ba-b603-5db0e8aaeabb
-- title:
--   Affine Stabilizer Vanishing: ev cmap
-- statement:
--   The Affine Stabilizer Vanishing construction uses the ev cmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/MapPartialProd.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/MapPartialProd.lean#L42-L46

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_43.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_MapPartialProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {G H K Y : Type} [Group G] [Group H] [Group K] [MulAction H Y]

theorem PositivityTheory.KB.AffineStabilizerVanishing.ev_cmap (ρ : G →* H) (f : K →* G) {m : ℕ} (F : (Fin (m + 1) → Y) → ℝ) (y : Y) (z : Chn K m) :
    ev ρ F y (cmap f m z) = ev (ρ.comp f) F y z := by sorry

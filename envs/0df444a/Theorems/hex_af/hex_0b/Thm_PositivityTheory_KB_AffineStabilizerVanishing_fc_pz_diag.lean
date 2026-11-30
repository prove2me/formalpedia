-- Prove2me | Theorems.hex_af.hex_0b.Thm_PositivityTheory_KB_AffineStabilizerVanishing_fc_pz_diag
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.fc_pz_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:26:04.468507+00:00
-- url     : https://prove2.me/theorems/af0b307b-27b2-41fe-812e-6d05269de0c3
-- title:
--   Affine Stabilizer Vanishing: fc pz diag
-- statement:
--   The Affine Stabilizer Vanishing construction uses the fc pz diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/TkFcPzTop.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/TkFcPzTop.lean#L57-L60

import Definitions.hex_09.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_EvFinsetSum
import Definitions.hex_bc.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_TkFcPzTop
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
variable {Y : Type}
variable (v : Y → Y) (f : ℕ → Y)

theorem PositivityTheory.KB.AffineStabilizerVanishing.fc_pz_diag (i : ℕ) : fc (i + 1) (pz v i f) = fc (i + 1) (pz v (i + 1) f) := by sorry

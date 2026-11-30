-- Prove2me | Theorems.hex_84.hex_35.Thm_PositivityTheory_KB_AffineStabilizerVanishing_pKey
-- name    : PositivityTheory.KB.AffineStabilizerVanishing.pKey
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:34:15.4563+00:00
-- url     : https://prove2.me/theorems/8435327f-8ee4-59cb-aef5-8f6ab08b6462
-- title:
--   Affine Stabilizer Vanishing: p Key
-- statement:
--   The Affine Stabilizer Vanishing construction uses the p Key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/PKey.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/PKey.lean#L13-L27

import Definitions.hex_a5.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_KeyGenAlt
import Definitions.hex_97.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PermMatrixMulApply
import Definitions.hex_c2.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_Affine
import Definitions.hex_26.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PKey
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB

theorem PositivityTheory.KB.AffineStabilizerVanishing.pKey (hT : PTransfer) : PKey := by sorry

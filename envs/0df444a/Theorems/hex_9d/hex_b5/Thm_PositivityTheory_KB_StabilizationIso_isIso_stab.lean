-- Prove2me | Theorems.hex_9d.hex_b5.Thm_PositivityTheory_KB_StabilizationIso_isIso_stab
-- name    : PositivityTheory.KB.StabilizationIso.isIso_stab
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:36:30.828596+00:00
-- url     : https://prove2.me/theorems/9db538ed-00a2-5099-a224-8209097b1389
-- title:
--   Stabilization Iso: is Iso stab
-- statement:
--   The Stabilization Iso construction uses the is Iso stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/BaseChangeStability/BaseChangeBijective.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/BaseChangeStability/BaseChangeBijective.lean#L24-L34

import Definitions.hex_e1.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_KStability
import Definitions.hex_89.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_DedekindSR
import Definitions.hex_39.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_GrpHComp
import Definitions.hex_a5.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_BaseChangeStability_BaseChangeBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory UpperTheory.V.KL
open scoped TensorProduct
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StabilizationIso

theorem PositivityTheory.KB.StabilizationIso.isIso_stab (R : Type) [CommRing R] [IsDedekindDomain R] (i n : ℕ) (hn : 2 * i + 4 ≤ n) :
    ∀ (m : ℕ) (h : n ≤ m), IsIso (grpHMap (stab R n m h) i) := by sorry

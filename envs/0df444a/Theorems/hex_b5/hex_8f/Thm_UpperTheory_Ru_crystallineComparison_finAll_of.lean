-- Prove2me | Theorems.hex_b5.hex_8f.Thm_UpperTheory_Ru_crystallineComparison_finAll_of
-- name    : UpperTheory.Ru.crystallineComparison.finAll_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T05:50:02.301635+00:00
-- url     : https://prove2.me/theorems/b58f1ef2-6c48-5da7-8fc1-591420c36a06
-- title:
--   crystalline Comparison: fin All of
-- statement:
--   The crystalline Comparison construction uses the fin All of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/FinAllOf.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/FinAllOf.lean#L11-L30

import Definitions.hex_3a.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_QuasiCompactOfProj
import Definitions.hex_b5.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_LocFacts
import Definitions.hex_2b.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ResidueExistence_ResEx
import Definitions.hex_9f.hex_ef.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FinAllOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open CrystallineSemistableComparison UpperTheory.Ru.crystallineComparison

theorem UpperTheory.Ru.crystallineComparison.finAll_of :
    (∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K] (r : Res l K) (f : ℕ), 0 < f → CIn l K r f) → UpperTheory.Gal.crystallineComparison.Br.FinAll := by sorry

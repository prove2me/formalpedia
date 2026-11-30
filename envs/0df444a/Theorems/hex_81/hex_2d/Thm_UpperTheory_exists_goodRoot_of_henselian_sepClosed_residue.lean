-- Prove2me | Theorems.hex_81.hex_2d.Thm_UpperTheory_exists_goodRoot_of_henselian_sepClosed_residue
-- name    : UpperTheory.exists_goodRoot_of_henselian_sepClosed_residue
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:43:56.674291+00:00
-- url     : https://prove2.me/theorems/812d04a6-2e61-5203-879e-3c8d9f5d1b10
-- title:
--   Upper Theory: exists good Root of henselian sep Closed residue
-- statement:
--   The Upper Theory construction uses the exists good Root of henselian sep Closed residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsGoodRootOfHenselianSepClosedResidue.lean#L28-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsGoodRootOfHenselianSepClosedResidue.lean#L28-L73

import Mathlib
import Definitions.hex_df.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsGoodRootOfHenselianSepClosedResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.Et

theorem UpperTheory.exists_goodRoot_of_henselian_sepClosed_residue :
    ∀ (A : Type) [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)] (q : ℕ), IsUnit (q : A) → ∃ ζ : A, GoodRoot q ζ := by sorry

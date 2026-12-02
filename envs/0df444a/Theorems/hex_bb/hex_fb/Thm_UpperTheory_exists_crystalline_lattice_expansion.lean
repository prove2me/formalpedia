-- Prove2me | Theorems.hex_bb.hex_fb.Thm_UpperTheory_exists_crystalline_lattice_expansion
-- name    : UpperTheory.exists_crystalline_lattice_expansion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:42:11.204031+00:00
-- url     : https://prove2.me/theorems/bbfb972c-a4a4-599f-9bf1-27be185e7e95
-- title:
--   Upper Theory: exists crystalline lattice expansion
-- statement:
--   The Upper Theory construction uses the exists crystalline lattice expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/ExistsCrystallineLatticeExpansion.lean#L111-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/ExistsCrystallineLatticeExpansion.lean#L111-L118

import Definitions.hex_25.hex_24.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VecZero
import Definitions.hex_7c.hex_e4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitOnOfDisj
import Definitions.hex_5e.hex_11.Def_Development_AutomorphicArithmetic_EtaleIdempotents_ExistsCrystallineLatticeExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison TensorProduct UpperTheory.Gal.crystallineComparison UpperTheory.Ru.crystallineComparison

theorem UpperTheory.exists_crystalline_lattice_expansion :
    ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (B : PB l K) (M : Model l K) (j : ℕ) (x : M.V j ⊗[ℚ_[l]] B.C),
        ∃ (ι : Type) (_ : Fintype ι) (v : ι → M.T j) (c : ι → Acris l) (r : ℕ), x = vec B M j r v c := by sorry

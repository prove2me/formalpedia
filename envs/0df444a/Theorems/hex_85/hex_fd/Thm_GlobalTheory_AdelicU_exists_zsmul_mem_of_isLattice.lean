-- Prove2me | Theorems.hex_85.hex_fd.Thm_GlobalTheory_AdelicU_exists_zsmul_mem_of_isLattice
-- name    : GlobalTheory.AdelicU.exists_zsmul_mem_of_isLattice
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:16:33.948133+00:00
-- url     : https://prove2.me/theorems/85fd44be-d40a-5c15-8587-7d30fda99aa7
-- title:
--   Adelic U: exists zsmul mem of is Lattice
-- statement:
--   The Adelic U construction uses the exists zsmul mem of is Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSingleMemLocalLatticeCompletion.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSingleMemLocalLatticeCompletion.lean#L11-L20

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_57.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsZsmulMemLattice
import Definitions.hex_aa.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingleMemLatLoc
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingleMemLocalLatticeCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.AdelicU

theorem GlobalTheory.AdelicU.exists_zsmul_mem_of_isLattice {E : Type} [Field E] [NumberField E] {n : ℕ}
    (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L] (x : Fin n → E) :
    ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ L := by sorry

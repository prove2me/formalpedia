-- Prove2me | Theorems.hex_57.hex_aa.Thm_GlobalTheory_EisRestrict_mem_lattice_zeroTorus
-- name    : GlobalTheory.EisRestrict.mem_lattice_zeroTorus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:40.96983+00:00
-- url     : https://prove2.me/theorems/57aa6e72-ee11-5550-bd21-2bf1f2af025d
-- title:
--   Eis Restrict: mem lattice zero Torus
-- statement:
--   The Eis Restrict construction uses the mem lattice zero Torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLatticeZeroTorus.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLatticeZeroTorus.lean#L55-L56

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Theorems.hex_e2.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_I2_TiledBoundaries_mem_lattice_zeroTorus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.EisRestrict
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {r : ℕ} (X Y : Matrix (Fin n) (Fin (r + 1)) E)

theorem GlobalTheory.EisRestrict.mem_lattice_zeroTorus {L : Submodule (𝓞 E) (Fin n → E)} {u : Fin (dim σ J X Y) → E} :
    u ∈ L0 σ J X Y L ↔ P σ J X Y *ᵥ u ∈ L := by sorry

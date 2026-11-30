-- Prove2me | Theorems.hex_59.hex_d8.Thm_GlobalTheory_FinGL_IrrProduct_exists_perm_of_kernel
-- name    : GlobalTheory.FinGL.IrrProduct.exists_perm_of_kernel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:14:11.38678+00:00
-- url     : https://prove2.me/theorems/59d82bdb-ab48-5044-a176-1eff35a9a2b9
-- title:
--   Irr Product: exists perm of kernel
-- statement:
--   The Irr Product construction uses the exists perm of kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalOfIrr.lean#L173-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalOfIrr.lean#L173-L182

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDiagActEq
import Definitions.hex_7f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsSimpleModuleOfFinrankEnd
import Definitions.hex_e8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveKernelCoindIntertwiningMapStatement
import Definitions.hex_f0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCoindIntertwinerOfDoubleCosetStatement
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermMatrixRepParabolicDoubleCosetStatement
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalLeviDatumPermBlocksMatchStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfNeZeroMapIsotypicSumOfCopiesStatement
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGLHomConjPermMatrixOfBlocksMatchStatement
import Definitions.hex_c8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroIntertwiningOfCommutingIsotypicFactoStatement
import Definitions.hex_8c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermOfBlockSizeBijectionStatement
import Definitions.hex_c9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviGeneratedCommutingBlockGLStatement
import Definitions.hex_2b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.Parabolic GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.IrrProduct
variable {F : Type} [Field F] {r : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable [Finite F] {b b' : Fin r → ℕ} {σ : Representation ℂ (blockTri (κ := F) b) V}
  {σ' : Representation ℂ (blockTri (κ := F) b') V'}
  {d : ℕ → ℕ} {W : ℕ → Type} [∀ c, AddCommGroup (W c)] [∀ c, Module ℂ (W c)]
  {ρ : ∀ c, Representation ℂ (GL (Fin (d c)) F) (W c)}
  {d' : ℕ → ℕ} {W' : ℕ → Type} [∀ c, AddCommGroup (W' c)] [∀ c, Module ℂ (W' c)]
  {ρ' : ∀ c, Representation ℂ (GL (Fin (d' c)) F) (W' c)}

theorem GlobalTheory.FinGL.IrrProduct.exists_perm_of_kernel (h : IsRegularCusp b σ d W ρ) (h' : IsRegularCusp b' σ' d' W' ρ')
    {K : GL (Fin r) F → V →ₗ[ℂ] V'}
    (hK : ∀ (p' : blockTri (κ := F) b') (g : GL (Fin r) F) (p : blockTri (κ := F) b),
      K ((p' : GL (Fin r) F) * g * (p : GL (Fin r) F)) = σ' p' ∘ₗ K g ∘ₗ σ p) {g : GL (Fin r) F} (hg : K g ≠ 0) :
    ∃ (w : Equiv.Perm (Fin r)) (p' : blockTri (κ := F) b') (p : blockTri (κ := F) b),
      g = (p' : GL (Fin r) F) * permGL F w * (p : GL (Fin r) F) ∧ ∀ i, IsoGL (ρ (b i)) (ρ' (b' (w i))) := by sorry

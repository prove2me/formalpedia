-- Prove2me | Theorems.hex_a3.hex_2f.Thm_GlobalTheory_FinGL_IrrProduct_isotypic_conj
-- name    : GlobalTheory.FinGL.IrrProduct.isotypic_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:14:06.867164+00:00
-- url     : https://prove2.me/theorems/a32f5efe-5a86-50b7-bec0-385c302f5441
-- title:
--   Irr Product: isotypic conj
-- statement:
--   The Irr Product construction uses the isotypic conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalOfIrr.lean#L53-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalOfIrr.lean#L53-L63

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
variable {G V V' W W' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

theorem GlobalTheory.FinGL.IrrProduct.isotypic_conj {τ τ' : Representation ℂ G V} {ρ : Representation ℂ G W} (π : G)
    (hτ : ∀ g, τ' g = τ (π * g * π⁻¹)) (h : IsIsotypicOf τ ρ) : IsIsotypicOf τ' ρ := by sorry

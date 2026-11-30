-- Prove2me | Theorems.hex_48.hex_fa.Thm_GlobalTheory_LatticeLocalGlobal_ext_components
-- name    : GlobalTheory.LatticeLocalGlobal.ext_components
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:52:08.349916+00:00
-- url     : https://prove2.me/theorems/48fa22ce-42cf-4970-a2d8-98d2d3b8101a
-- title:
--   Lattice Local Global: ext components
-- statement:
--   The Lattice Local Global construction uses the ext components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemAdelicLatticeIffLocalSelfDualCompletion.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemAdelicLatticeIffLocalSelfDualCompletion.lean#L24-L34

import Mathlib
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_fa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ImportsBis
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.LatticeLocalGlobal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]

theorem GlobalTheory.LatticeLocalGlobal.ext_components (z z' : Af F ⊗[F] E)
    (h : ∀ v : HeightOneSpectrum (𝓞 F),
      Algebra.TensorProduct.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v) (AlgHom.id F E) z =
        Algebra.TensorProduct.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v) (AlgHom.id F E) z') : z = z' := by sorry

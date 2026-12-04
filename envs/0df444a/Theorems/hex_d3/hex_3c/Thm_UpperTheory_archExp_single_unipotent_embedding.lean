-- Prove2me | Theorems.hex_d3.hex_3c.Thm_UpperTheory_archExp_single_unipotent_embedding
-- name    : UpperTheory.archExp_single_unipotent_embedding
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:52:41.540573+00:00
-- url     : https://prove2.me/theorems/d33c210d-b7f6-532c-a18e-6689c9ddf486
-- title:
--   Upper Theory: arch Exp single unipotent embedding
-- statement:
--   The Upper Theory construction uses the arch Exp single unipotent embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ArchExpSingleUnipotentEmbedding.lean#L51-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ArchExpSingleUnipotentEmbedding.lean#L51-L80

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_22.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockDiagConjUnipotentLinear
import Definitions.hex_7a.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsSiegel
import Definitions.hex_c4.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ArchExpSingleUnipotentEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V.Af.Fin
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
open GroundTheory.Automorphic.CuspidalSpectrum

theorem UpperTheory.archExp_single_unipotent_embedding :
    ∀ (K : Type) [Field K] [NumberField K] (r s : ℕ) (i : Fin r) (j : Fin s) (x : mixedSpace K), ∀ ψ ∈ NInv K (r + s) r, lam K (r + s) (Matrix.single (Fin.castAdd s i) (Fin.natAdd r j) x) ψ ∈ Van K r s := by sorry

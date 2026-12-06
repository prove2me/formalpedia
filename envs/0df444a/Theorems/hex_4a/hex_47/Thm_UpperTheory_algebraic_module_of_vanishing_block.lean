-- Prove2me | Theorems.hex_4a.hex_47.Thm_UpperTheory_algebraic_module_of_vanishing_block
-- name    : UpperTheory.algebraic_module_of_vanishing_block
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:32:57.793481+00:00
-- url     : https://prove2.me/theorems/4a473e08-7b13-56c4-b111-3d656f98e578
-- title:
--   Upper Theory: algebraic module of vanishing block
-- statement:
--   The Upper Theory construction uses the algebraic module of vanishing block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/AlgebraicModuleOfVanishingBlock.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/AlgebraicModuleOfVanishingBlock.lean#L18-L37

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_13.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgModQuantumDetLeviBlocksOfParabolic
import Definitions.hex_67.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgModBotOfMemAdjoinCommuting
import Definitions.hex_fb.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QdetGeneratesUniversalEnvelopingCentre
import Definitions.hex_9e.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GenGlRelationsAndCommuteOfIsLie
import Definitions.hex_29.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UActionMemUnipotentInvariant
import Definitions.hex_c4.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ArchExpSingleUnipotentEmbedding
import Definitions.hex_1e.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgebraicModuleOfVanishingBlock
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

theorem UpperTheory.algebraic_module_of_vanishing_block :
    ∀ (K : Type) [Field K] [NumberField K] (r s : ℕ) (S : Submodule ℂ (archSmooth K (r + s))), S ≤ NInv K (r + s) r → Centre S → ∀ (ι : Type) [Fintype ι] (D : Idem (mixedSpace K) ι) (τ : ι) (u : ℂ), AlgMod S (Van K r s) (archCapBlock D (e1 r s) τ u) ∧ AlgMod S (Van K r s) (archCapBlock D (e2 r s) τ u) := by sorry

-- Prove2me | Theorems.hex_c8.hex_4c.Thm_GlobalTheory_CompanionTheory_Leib_genericProdIff_of_whitHeredity
-- name    : GlobalTheory.CompanionTheory.Leib.genericProdIff_of_whitHeredity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:37:00.601583+00:00
-- url     : https://prove2.me/theorems/c84cbd39-3b29-5988-bf18-126041af4f77
-- title:
--   Leib: generic Prod Iff of whit Heredity
-- statement:
--   The Leib construction uses the generic Prod Iff of whit Heredity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerHeredityGenericProduct.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerHeredityGenericProduct.lean#L42-L49

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_2c.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityGenericProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Leib

theorem GlobalTheory.CompanionTheory.Leib.genericProdIff_of_whitHeredity (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] : WhitHeredity k → GenericProdIff k := by sorry

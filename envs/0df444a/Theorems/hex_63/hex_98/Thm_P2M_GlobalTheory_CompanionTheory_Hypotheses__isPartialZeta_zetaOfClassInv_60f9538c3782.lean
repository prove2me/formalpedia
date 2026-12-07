-- Prove2me | Theorems.hex_63.hex_98.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__isPartialZeta_zetaOfClassInv_60f9538c3782
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__isPartialZeta_zetaOfClassInv_60f9538c3782
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:06.53999+00:00
-- url     : https://prove2.me/theorems/6398315d-595f-5eb0-9b90-690155774593
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  is Partial Zeta zeta Of Class Inv 60f9538c3782: P2 M Global Theory Companion Theory Hypotheses  is Partial Zeta zeta Of Class Inv 60f9538c3782
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  is Partial Zeta zeta Of Class Inv 60f9538c3782 construction uses the P2 M Global Theory Companion Theory Hypotheses  is Partial Zeta zeta Of Class Inv 60f9538c3782 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaFunctionalEquation.lean#L104-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaFunctionalEquation.lean#L104-L120

import Mathlib
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_81.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHeckeCharacterOfClassGroup
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardOpenSubgroupLeKerInv
import Definitions.hex_93.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConductorEqTopOfStandardOpen
import Definitions.hex_e4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteEmbeddingMemStandardOpenSubgroup
import Definitions.hex_e4.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiscrNormConductorEqDFOfUnramified
import Definitions.hex_26.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootNumberEqDifferentCoeff
import Definitions.hex_36.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleSectionMemStandardOpenSubgroup
import Definitions.hex_5d.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumAddCharOfMulMulOfMulInv
import Definitions.hex_12.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalEquationOfUnramified
import Definitions.hex_33.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup GlobalTheory.CompanionTheory.PartialZeta
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__isPartialZeta_zetaOfClassInv_60f9538c3782 (C : ClassGroup (𝓞 F)) :
    GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.IsPartialZeta C (zetaOfClassInv C) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«isPartialZeta_zetaOfClassInv» := P2M_GlobalTheory_CompanionTheory_Hypotheses__isPartialZeta_zetaOfClassInv_60f9538c3782

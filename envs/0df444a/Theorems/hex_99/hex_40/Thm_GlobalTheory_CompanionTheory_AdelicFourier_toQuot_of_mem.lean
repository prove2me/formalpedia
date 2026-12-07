-- Prove2me | Theorems.hex_99.hex_40.Thm_GlobalTheory_CompanionTheory_AdelicFourier_toQuot_of_mem
-- name    : GlobalTheory.CompanionTheory.AdelicFourier.toQuot_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:04:49.704329+00:00
-- url     : https://prove2.me/theorems/994049dc-e48d-570f-b981-f385e938143e
-- title:
--   Adelic Fourier: to Quot of mem
-- statement:
--   The Adelic Fourier construction uses the to Quot of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ElementarySubgroupInvariance.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ElementarySubgroupInvariance.lean#L62-L64

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Definitions.hex_cd.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementarySubgroupInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.CompactAbelianFourier
open scoped NumberField.AdeleRing ComplexConjugate Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicFourier
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GlobalTheory.CompanionTheory.AdelicFourier.toQuot_of_mem {x : ι → 𝔸[K]} (hx : x ∈ vecLattice K ι) : toQuot x = 1 := by sorry

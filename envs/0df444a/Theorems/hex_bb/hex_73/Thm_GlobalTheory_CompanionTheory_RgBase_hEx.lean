-- Prove2me | Theorems.hex_bb.hex_73.Thm_GlobalTheory_CompanionTheory_RgBase_hEx
-- name    : GlobalTheory.CompanionTheory.RgBase.hEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:59.040488+00:00
-- url     : https://prove2.me/theorems/bb73b35d-3a55-5b37-9307-58c5247c9ba3
-- title:
--   Rg Base: h Ex
-- statement:
--   The Rg Base construction uses the h Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianExistencePrinciple.lean#L32-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianExistencePrinciple.lean#L32-L59

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_e4.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianExistencePrinciple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgBase
open PositivityTheory.Rg.Base1
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.RgBase.hEx : HEx := by sorry

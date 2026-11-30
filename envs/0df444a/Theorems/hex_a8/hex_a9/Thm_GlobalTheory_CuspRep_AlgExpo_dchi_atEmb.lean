-- Prove2me | Theorems.hex_a8.hex_a9.Thm_GlobalTheory_CuspRep_AlgExpo_dchi_atEmb
-- name    : GlobalTheory.CuspRep.AlgExpo.dchi_atEmb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:39:24.674253+00:00
-- url     : https://prove2.me/theorems/a8a9b7da-f94d-5200-ae61-b3e2dda0e4bc
-- title:
--   Alg Expo: dchi at Emb
-- statement:
--   The Alg Expo construction uses the dchi at Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgebraicHeckeCharOfWeightOfIntegerExpo.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgebraicHeckeCharOfWeightOfIntegerExpo.lean#L13-L21

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_d8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgebraicHeckeCharOfWeightOfIntegerExpo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.CuspRep GlobalTheory.CuspRep.InfType
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.AlgExpo
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.CuspRep.AlgExpo.dchi_atEmb (χ : HChar E) (τ : E →+* ℂ) (z : ℂ) :
    dchi χ (atEmb τ z) = expo χ τ * z + expo χ (ComplexEmbedding.conjugate τ) * starRingEnd ℂ z := by sorry

-- Prove2me | Theorems.hex_b8.hex_9b.Thm_GlobalTheory_RatDarbouxTransferF_finrank_AEF
-- name    : GlobalTheory.RatDarbouxTransferF.finrank_AEF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:45:07.275058+00:00
-- url     : https://prove2.me/theorems/b89b49fb-4b9e-5ad1-9093-309dcb83e643
-- title:
--   Rat Darboux Transfer F: finrank AEF
-- statement:
--   The Rat Darboux Transfer F construction uses the finrank AEF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxCoordsTransferHaarFundamentalDomainCm.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxCoordsTransferHaarFundamentalDomainCm.lean#L18-L25

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLintegralSqEqMulSetLIntegralThetaTransformStatement
import Definitions.hex_aa.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordsTransferHaarFundamentalDomainCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.RatDarbouxTransferF

theorem GlobalTheory.RatDarbouxTransferF.finrank_AEF (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] :
    Module.Free (AF F) (AF F ⊗[F] E) ∧ Module.Finite (AF F) (AF F ⊗[F] E) ∧
    Module.finrank (AF F) (AF F ⊗[F] E) = Module.finrank F E := by sorry

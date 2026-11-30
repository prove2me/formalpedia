-- Prove2me | Theorems.hex_d5.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_HT_Lagr_algebraMap_injective
-- name    : GlobalTheory.CompanionTheory.Ar.HT.Lagr.algebraMap_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:46:53.331414+00:00
-- url     : https://prove2.me/theorems/d500107b-c05f-5310-af13-590eefbd2a24
-- title:
--   Lagr: algebra Map injective
-- statement:
--   The Lagr construction uses the algebra Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TateMapDualHomBidual.lean#L114-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TateMapDualHomBidual.lean#L114-L123

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDivGroup WithConv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.Lagr
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]

theorem GlobalTheory.CompanionTheory.Ar.HT.Lagr.algebraMap_injective [IsDomain O] [Algebra ℤ_[p] O] (hp : (p : O) ≠ 0) :
    Function.Injective (algebraMap ℤ_[p] O) := by sorry

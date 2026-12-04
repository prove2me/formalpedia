-- Prove2me | Theorems.hex_cd.hex_8d.Thm_P2M_GlobalTheory_CoverModel_finite_comap__8a9fd10b37ce
-- name    : P2M_GlobalTheory_CoverModel_finite_comap__8a9fd10b37ce
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:07:58.194345+00:00
-- url     : https://prove2.me/theorems/cd8d2e88-c1c4-5016-babb-494c7ab5752a
-- title:
--   P2 M Global Theory Cover Model finite comap  8a9fd10b37ce: P2 M Global Theory Cover Model finite comap  8a9fd10b37ce
-- statement:
--   The P2 M Global Theory Cover Model finite comap  8a9fd10b37ce construction uses the P2 M Global Theory Cover Model finite comap  8a9fd10b37ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ModelsAreCoverSeries.lean#L339-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ModelsAreCoverSeries.lean#L339-L346

import Mathlib
import Definitions.hex_ef.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BarMatrix
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_43.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContra
import Definitions.hex_3c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesHarishChandra
import Definitions.hex_27.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModelsAreCoverSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Links Formalism.IndefR.Mult Matrix MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters GlobalTheory.RealPar GlobalTheory.ConjDS GlobalTheory.CoverDS GlobalTheory.Chain.RealIt.LocalFromCover
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoverModel
variable {p q n : ℕ}
variable {ε : Fin n → Bool} {φ : Mat p q → Matrix (Fin n) (Fin n) ℂ}
variable {s : ℂ →+* ℂ} [RingHomInvPair s s] {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

theorem P2M_GlobalTheory_CoverModel_finite_comap__8a9fd10b37ce (U : H ≃ₛₗᵢ[s] H') (S : Submodule ℂ H') [FiniteDimensional ℂ S] :
    FiniteDimensional ℂ (S.comap (U.toLinearEquiv : H →ₛₗ[s] H')) := by sorry

alias «GlobalTheory».«CoverModel».«finite_comap'» := P2M_GlobalTheory_CoverModel_finite_comap__8a9fd10b37ce

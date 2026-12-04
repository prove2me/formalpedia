-- Prove2me | Theorems.hex_80.hex_75.Thm_GlobalTheory_RatTrace_mem_of_coefQ_ne_zero
-- name    : GlobalTheory.RatTrace.mem_of_coefQ_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:22:20.23124+00:00
-- url     : https://prove2.me/theorems/80751957-6002-5f76-9c0f-683c94dd4ae5
-- title:
--   Rat Trace: mem of coef Q ne zero
-- statement:
--   The Rat Trace construction uses the mem of coef Q ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalIsometryVacuumScalarGaussSumIntegral.lean#L320-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalIsometryVacuumScalarGaussSumIntegral.lean#L320-L330

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_a7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPoincareSeriesThetaVacuumStatement
import Definitions.hex_bd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldPoincareSeriesLatticeFourierStatement
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteRationalPointsCompletedLattice
import Definitions.hex_90.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsometryVacuumScalarGaussSumIntegral
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.RatAut
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatTrace
open GlobalTheory.SplitScalar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}

theorem GlobalTheory.RatTrace.mem_of_coefQ_ne_zero {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ}
    {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ} {LS : Set (Fin S.rank → D.host.E)}
    {LT : Set (Fin T.rank → D.host.E)} {w : 𝓞 D.host.E} {u : XF S T} {y : Matrix (Fin T.rank) (Fin S.rank) D.host.E}
    (h : coefQ ψ S T sS sT LS LT w u y ≠ 0) : finX S T y + u ∈ latF S T LS LT := by sorry

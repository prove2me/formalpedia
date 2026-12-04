-- Prove2me | Theorems.hex_56.hex_21.Thm_GlobalTheory_AdTh_SourceBasis_formAt_cplx
-- name    : GlobalTheory.AdTh.SourceBasis.formAt_cplx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:55:33.160666+00:00
-- url     : https://prove2.me/theorems/5621af35-7bb1-5c77-88e2-3f1dc2d14797
-- title:
--   Source Basis: form At cplx
-- statement:
--   The Source Basis construction uses the form At cplx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PureTensorOMulSource.lean#L118-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PureTensorOMulSource.lean#L118-L127

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergDerivativeThetaFunctionLaws
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLaws
import Definitions.hex_a2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealSmulSplit
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOMulSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SourceBasis
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
local notation "dR" => Formalism.IndefR.Datum.dRho (heisO ψ S T) θ

theorem GlobalTheory.AdTh.SourceBasis.formAt_cplx (τ : D.what₂.Tau) {s : Matrix (Fin T.rank) (Fin T.rank) ℂ}
    (hs : sᴴ * gramAt D T τ = gramAt D T τ * s) (x y : Matrix (Fin T.rank) (Fin S.rank) ℂ) :
    formAt S T τ (cplxO 1 s x) y = -formAt S T τ x (cplxO 1 s y) := by sorry

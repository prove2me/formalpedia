-- Prove2me | Theorems.hex_9e.hex_52.Thm_GlobalTheory_RowClaim_RealTypeOf_arg_eq
-- name    : GlobalTheory.RowClaim.RealTypeOf.arg_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:12:29.361228+00:00
-- url     : https://prove2.me/theorems/9e521a99-8a30-50f0-a624-4e187dcd64be
-- title:
--   Real Type Of: arg eq
-- statement:
--   The Real Type Of construction uses the arg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealModelSq.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealModelSq.lean#L37-L48

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_f4.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealDataStabilizer
import Definitions.hex_85.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemLevelOfThetaDatumNeZero
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelCoefficientSpaceRealPoints
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_e9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealModelSq
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus posDef_dual)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowClaim GlobalTheory.RowClaim.RealTypeOf
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc)

theorem GlobalTheory.RowClaim.RealTypeOf.arg_eq (θ : InfFam D) (Ψ : GLf G → WtSp G) (h : GA D (G.V (.top 0))) :
    rhoK (LaP G) (invTrK (GlobalTheory.CoefModel.realGL θ (Xp G) h⁻¹))
      (GlobalTheory.CoefModel.mapVV D.what₂.embLL (LaP G) (Ψ (Formalism.IndefR.Lev.finE (Xp G) h))) =
    wtTopEquiv G (rhoK (wt G (.top 0)) (invTrK (GlobalTheory.CoefModel.realGL θ (G.V (.top 0)) h⁻¹))
        (psiC Ψ (GlobalTheory.IndefiniteRowSideFullHecke.BasisPolynomialParabolics.fp (G.V (.top 0)) h))) := by sorry

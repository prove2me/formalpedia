-- Prove2me | Theorems.hex_8b.hex_21.Thm_P2M_GlobalTheory_PairLift_LowCusp_liftInt_add__7c0fa4f5164b
-- name    : P2M_GlobalTheory_PairLift_LowCusp_liftInt_add__7c0fa4f5164b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:30:54.885779+00:00
-- url     : https://prove2.me/theorems/8b21fa84-afcb-5ba1-8661-afb58e63c2b7
-- title:
--   P2 M Global Theory Pair Lift Low Cusp lift Int add  7c0fa4f5164b: P2 M Global Theory Pair Lift Low Cusp lift Int add  7c0fa4f5164b
-- statement:
--   The P2 M Global Theory Pair Lift Low Cusp lift Int add  7c0fa4f5164b construction uses the P2 M Global Theory Pair Lift Low Cusp lift Int add  7c0fa4f5164b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftsCuspidalOfLowerTowerLiftsVanish.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftsCuspidalOfLowerTowerLiftsVanish.lean#L40-L46

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_f8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLowerWittTowerIsotropicSplitEmbeddingStatement
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumOfSplittingCharactersStatement
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_00.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftsCuspidalOfLowerTowerLiftsVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PairLift GlobalTheory.PairLift.LowCusp
variable {D : D7}

theorem P2M_GlobalTheory_PairLift_LowCusp_liftInt_add__7c0fa4f5164b {G H S : Type*} [MeasurableSpace H] {ν : Measure H} {𝓕 : Set H} {th : G → H → S → ℂ} {s : S}
    {φ φ' : H → ℂ} {g : G} (h : IntegrableOn (fun x => th g x s * φ x) 𝓕 ν)
    (h' : IntegrableOn (fun x => th g x s * φ' x) 𝓕 ν) :
    Lift.liftInt ν 𝓕 th s (φ + φ') g = Lift.liftInt ν 𝓕 th s φ g + Lift.liftInt ν 𝓕 th s φ' g := by sorry

alias «GlobalTheory».«PairLift».«LowCusp».«liftInt_add'» := P2M_GlobalTheory_PairLift_LowCusp_liftInt_add__7c0fa4f5164b

-- Prove2me | Theorems.hex_9f.hex_a7.Thm_GlobalTheory_FinPl_BoxDatum_isPlaceModel_boxMap
-- name    : GlobalTheory.FinPl.BoxDatum.isPlaceModel_boxMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:11:26.639426+00:00
-- url     : https://prove2.me/theorems/9fa7cdd9-f361-5d14-91e8-5825e184f7fc
-- title:
--   Box Datum: is Place Model box Map
-- statement:
--   The Box Datum construction uses the is Place Model box Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDatumBoxTensorLineOverVacuum.lean#L227-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDatumBoxTensorLineOverVacuum.lean#L227-L268

import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
import Definitions.hex_68.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtendByZeroTargetTensorRowProduct
import Definitions.hex_ba.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumCarriedBackToBaseVacuum
import Definitions.hex_d3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNsmulHalf
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledFiniteMatrixMemLattice
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_fd.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumBoxTensorLineOverVacuum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair cosetInd withRow)
open GlobalTheory.FinPl.ExtZero (colFun rowFun)
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.BoxDatum
variable {D : D7}
variable {S X T L : HSp D}
variable {o : OrthDec X T L} {ΛX : AddSubgroup (WO S X)} {ΛT : AddSubgroup (WO S T)} {ΛL : AddSubgroup (WO S L)} {N : ℕ}
  {e : AE D}

theorem GlobalTheory.FinPl.BoxDatum.isPlaceModel_boxMap {ψ : AddChar (AF D.host.F) ℂ} (h : Near o ΛX ΛT ΛL N) {f₂ : WO S T → ℂ} {f₃ : WO S L → ℂ}
    {T₂ : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)} {T₃ : (WO S L → ℂ) →ₗ[ℂ] (WO S L → ℂ)}
    (h₂ : IsPlaceModel ψ (symplO S T) (heisO ψ S T) e ΛT 1 f₂ T₂)
    (h₃ : IsPlaceModel ψ (symplO S L) (heisO ψ S L) e ΛL 1 f₃ T₃) :
    IsPlaceModel ψ (symplO S X) (heisO ψ S X) e ΛX 1 (boxMap o S T₂ T₃ (halfInd e ΛX)) (boxMap o S T₂ T₃) := by sorry

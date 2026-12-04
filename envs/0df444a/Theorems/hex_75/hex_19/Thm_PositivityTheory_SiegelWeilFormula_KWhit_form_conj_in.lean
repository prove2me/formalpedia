-- Prove2me | Theorems.hex_75.hex_19.Thm_PositivityTheory_SiegelWeilFormula_KWhit_form_conj_in
-- name    : PositivityTheory.SiegelWeilFormula.KWhit.form_conj_in
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:25:54.049824+00:00
-- url     : https://prove2.me/theorems/7519d76c-429b-5833-bab1-48bac0ad34b4
-- title:
--   KWhit: form conj in
-- statement:
--   The KWhit construction uses the form conj in property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/ParabolicLowerBlockZero.lean#L98-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/ParabolicLowerBlockZero.lean#L98-L105

import Definitions.hex_79.hex_7d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_WhitKOfSteps
import Definitions.hex_d6.hex_d4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_ParabolicLowerBlockZero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
open PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem PositivityTheory.SiegelWeilFormula.KWhit.form_conj_in (c : R →+* R) {X Y M J : Matrix ι ι R} (hXY : X * Y = 1) (hM : Mᵀ * J * M.map c = J) :
    (Y * M * X)ᵀ * (Xᵀ * J * X.map c) * (Y * M * X).map c = Xᵀ * J * X.map c := by sorry

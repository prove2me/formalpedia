-- Prove2me | Theorems.hex_72.hex_e9.Thm_P2M_PositivityTheory_SiegelWeilFormula_KWhit_meas_hermND__e0f3a42bf2c0
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KWhit_meas_hermND__e0f3a42bf2c0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:57:48.439685+00:00
-- url     : https://prove2.me/theorems/72e9e861-a193-577a-aebc-278a4277f22b
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KWhit meas herm ND  e0f3a42bf2c0: P2 M Positivity Theory Siegel Weil Formula KWhit meas herm ND  e0f3a42bf2c0
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KWhit meas herm ND  e0f3a42bf2c0 construction uses the P2 M Positivity Theory Siegel Weil Formula KWhit meas herm ND  e0f3a42bf2c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/MeasND.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/MeasND.lean#L46-L52

import Definitions.hex_92.hex_94.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_IsPureTIff
import Definitions.hex_06.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_MeasProps
import Definitions.hex_b2.hex_10.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_MeasND
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
open PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_KWhit_meas_hermND__e0f3a42bf2c0 (d : SD σ) {η : E} (hη : η ≠ 0) (hh : ∀ i j, σ (η * d.A.J j i) = η * d.A.J i j) :
    HeckeCharacterZeroLocus.SiegelWeilU.IsHermND σ (Jd d η) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KWhit».«meas_hermND'» := P2M_PositivityTheory_SiegelWeilFormula_KWhit_meas_hermND__e0f3a42bf2c0

-- Prove2me | Theorems.hex_92.hex_30.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_uM_neg__cc1eb7ebbcad
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_uM_neg__cc1eb7ebbcad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:53:20.439548+00:00
-- url     : https://prove2.me/theorems/9230d5c9-7b14-5bc0-9d02-cf347d5b25f9
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act C5 Coord K u M neg  cc1eb7ebbcad: P2 M Positivity Theory Siegel Weil Formula Act C5 Coord K u M neg  cc1eb7ebbcad
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act C5 Coord K u M neg  cc1eb7ebbcad construction uses the P2 M Positivity Theory Siegel Weil Formula Act C5 Coord K u M neg  cc1eb7ebbcad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalCoordinates/RationalCoordinateCountability/ContinuousFrameUM.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalCoordinates/RationalCoordinateCountability/ContinuousFrameUM.lean#L46-L49

import Definitions.hex_61.hex_c0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_EisensteinNormSumRationalInvariant
import Definitions.hex_b2.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousCj
import Definitions.hex_f0.hex_35.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_ContinuousFrameUM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} {R : RD d} {L : LD d}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_uM_neg__cc1eb7ebbcad (h : Hyp L nb uM nb' w₁ cM δ) (u : Fin L.n → AE F E) : uM (-u) = (uM u)⁻¹ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«C5».«CoordK».«uM_neg'» := P2M_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_uM_neg__cc1eb7ebbcad

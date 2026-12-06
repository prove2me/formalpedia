-- Prove2me | Theorems.hex_51.hex_c8.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_cM_zero__b82f0eacd75c
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_cM_zero__b82f0eacd75c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:53:31.061371+00:00
-- url     : https://prove2.me/theorems/51c862d6-22d4-5fbd-b701-f6ee86416828
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act C5 Coord K c M zero  b82f0eacd75c: P2 M Positivity Theory Siegel Weil Formula Act C5 Coord K c M zero  b82f0eacd75c
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act C5 Coord K c M zero  b82f0eacd75c construction uses the P2 M Positivity Theory Siegel Weil Formula Act C5 Coord K c M zero  b82f0eacd75c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalCoordinates/RationalCoordinateCountability/ContinuousFrameUM.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalCoordinates/RationalCoordinateCountability/ContinuousFrameUM.lean#L109-L112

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

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_cM_zero__b82f0eacd75c (h : Hyp L nb uM nb' w₁ cM δ) (u : Fin L.n → AE F E) : cM (u, 0) = uM u := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«C5».«CoordK».«cM_zero'» := P2M_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_cM_zero__b82f0eacd75c

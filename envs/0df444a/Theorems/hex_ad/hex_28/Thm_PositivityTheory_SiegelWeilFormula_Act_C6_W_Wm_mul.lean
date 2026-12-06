-- Prove2me | Theorems.hex_ad.hex_28.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_W_Wm_mul
-- name    : PositivityTheory.SiegelWeilFormula.Act.C6.W.Wm_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:17:41.195559+00:00
-- url     : https://prove2.me/theorems/ad281bbb-74d8-5158-9e25-cefc79afd208
-- title:
--   W: Wm mul
-- statement:
--   The W construction uses the Wm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/UnipotentBlockCornerEmbedded.lean#L236-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/UnipotentBlockCornerEmbedded.lean#L236-L240

import Definitions.hex_02.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_PartialDerivativeAlgebra
import Definitions.hex_8a.hex_6a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ShiftCoordinatesColumn
import Definitions.hex_e6.hex_fb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_UnipotentBlockCornerEmbedded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory.SiegelWeilFormula.Act.C4 PositivityTheory.SiegelWeilFormula.Act.C4.Bq PositivityTheory.SiegelWeilFormula.Act.C5
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C6
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} {L : LD d}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}
open PositivityTheory.SiegelWeilFormula.Act.C6.W

theorem PositivityTheory.SiegelWeilFormula.Act.C6.W.Wm_mul (a b a' b' : AE F E) (h1 : a * a' = 1) (h2 : b * b' = 1) : Wm L a b * Wm L b' a' = 1 := by sorry

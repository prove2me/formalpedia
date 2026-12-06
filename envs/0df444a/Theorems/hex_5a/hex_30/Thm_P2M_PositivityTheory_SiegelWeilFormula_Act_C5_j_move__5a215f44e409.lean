-- Prove2me | Theorems.hex_5a.hex_30.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C5_j_move__5a215f44e409
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_C5_j_move__5a215f44e409
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:50:52.811388+00:00
-- url     : https://prove2.me/theorems/5a3001a8-f8d6-54fd-a2f9-28e0ab2137ea
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act C5 j move  5a215f44e409: P2 M Positivity Theory Siegel Weil Formula Act C5 j move  5a215f44e409
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act C5 j move  5a215f44e409 construction uses the P2 M Positivity Theory Siegel Weil Formula Act C5 j move  5a215f44e409 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/HomExtensionByZeroOrthDecompRational.lean#L443-L488
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/HomExtensionByZeroOrthDecompRational.lean#L443-L488

import Definitions.hex_80.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ProjectedBlockUpperSum
import Definitions.hex_ef.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_HomExtensionByZeroOrthDecompRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5
open JC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (R : RD d) (L : LD d)
variable {R L}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_C5_j_move__5a215f44e409 (h : Hyp L nb uM nb' w₁ cM δ) (u : Fin L.n → AE F E) (β'' : nA σ L.Y L.b) :
    ∃ (B : Fin L.n → AE F E) (A : AF F), ∀ b a, L.j (nb' β'') * (sM R L b * cM (u, a)) =
      sM R L (b + B) * cM (u, a + A) * L.j (nb' β'') := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«C5».«j_move'» := P2M_PositivityTheory_SiegelWeilFormula_Act_C5_j_move__5a215f44e409

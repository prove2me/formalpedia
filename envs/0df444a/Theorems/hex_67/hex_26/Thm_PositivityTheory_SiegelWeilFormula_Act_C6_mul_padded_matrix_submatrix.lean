-- Prove2me | Theorems.hex_67.hex_26.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_mul_padded_matrix_submatrix
-- name    : PositivityTheory.SiegelWeilFormula.Act.C6.mul_padded_matrix_submatrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:43:05.076195+00:00
-- url     : https://prove2.me/theorems/67263c02-0adb-5a43-b304-0d86aced8f9c
-- title:
--   C6: mul padded matrix submatrix
-- statement:
--   The C6 construction uses the mul padded matrix submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/PaddedMatrixIdentity/Conjpar.lean#L33-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/PaddedMatrixIdentity/Conjpar.lean#L33-L46

import Definitions.hex_7a.hex_9b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_GeometricRayBounds
import Definitions.hex_c5.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_PaddedMatrixIdentity_Conjpar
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
open PositivityTheory.SiegelWeilFormula.Act.C4
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C6
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} {L : LD d}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}

theorem PositivityTheory.SiegelWeilFormula.Act.C6.mul_padded_matrix_submatrix (B : Matrix (Fin L.n ⊕ Fin L.n) (Fin L.n ⊕ Fin L.n) (AE F E))
    (N : Matrix (Fin d.n ⊕ Fin d.n) (Fin d.n ⊕ Fin d.n) (AE F E)) :
    (N * padM L B).submatrix (emS L) (emS L) = N.submatrix (emS L) (emS L) * B := by sorry

-- Prove2me | Theorems.hex_d3.hex_0c.Thm_PositivityTheory_SiegelWeilFormula_Ldexa_eD_frame
-- name    : PositivityTheory.SiegelWeilFormula.Ldexa.eD_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:22:59.013802+00:00
-- url     : https://prove2.me/theorems/d30cf48a-9c7f-554c-b0fd-620688f769bc
-- title:
--   Ldexa: e D frame
-- statement:
--   The Ldexa construction uses the e D frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/BilinearFormExamples/EDApply.lean#L39-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/BilinearFormExamples/EDApply.lean#L39-L50

import Definitions.hex_c4.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SDarb
import Definitions.hex_37.hex_41.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_BilinearFormExamples_EQSymmApply
import Definitions.hex_69.hex_af.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_BilinearFormExamples_EDApply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexa
open PositivityTheory.SiegelWeilFormula.Ald
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {m n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.Ldexa.eD_frame [FiniteDimensional F E] (σ : E →ₐ[F] E) (J : Matrix (Fin m) (Fin m) E) (bs : Module.Basis (Fin 2) F E)
    (b : GL (Fin n ⊕ Fin n) E) (hP : IsUnit (Pm (n := n) σ J bs).det) (Z X : Mx F E m n) :
    eD σ J bs b hP (Z * (incM F b.1.toCols₁)ᵀ + X * (incM F b.1.toCols₂)ᵀ) = (crdB bs X, fun k => Bf σ J Z (Ek bs k)) := by sorry

-- Prove2me | Theorems.hex_8b.hex_17.Thm_PositivityTheory_Groth_SegJ_jmL_seg
-- name    : PositivityTheory.Groth.SegJ.jmL_seg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:06:16.38796+00:00
-- url     : https://prove2.me/theorems/8b173e8e-babc-5354-ab5b-42abf746ed28
-- title:
--   Seg J: jm L seg
-- statement:
--   The Seg J construction uses the jm L seg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/JhMultSegCl.lean#L71-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/JhMultSegCl.lean#L71-L86

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_65.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentTermInjectiveStatement
import Definitions.hex_5f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorProductDeterminesFactorClassesStatement
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_73.hex_65.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_JhMultSegCl
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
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
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open PositivityTheory.Groth.SegJ
open Classical

theorem PositivityTheory.Groth.SegJ.jmL_seg (hA : GlobalTheory.Published.IrreducibleAdmissibleGL)
    {Z : ∀ Δ : Segment k, IrrCl (GL (Fin (Δ.len * Δ.d)) k)} (hZ : IsSegmentClass k Z) (Δ : Segment k)
    (W : List (IrrGL k)) (hW : ∀ w ∈ W, w.1 = Δ.d) (hl : W.length = Δ.len) :
    jmL W (IrrGL.rep (⟨Δ.len * Δ.d, Z Δ⟩ : IrrGL k)) = if W = List.ofFn Δ.term then 1 else 0 := by sorry

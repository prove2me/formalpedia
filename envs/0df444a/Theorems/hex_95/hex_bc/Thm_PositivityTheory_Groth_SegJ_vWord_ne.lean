-- Prove2me | Theorems.hex_95.hex_bc.Thm_PositivityTheory_Groth_SegJ_vWord_ne
-- name    : PositivityTheory.Groth.SegJ.vWord_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:06:49.5502+00:00
-- url     : https://prove2.me/theorems/95bcb6c2-7df5-5498-a4ba-841a0d040feb
-- title:
--   Seg J: v Word ne
-- statement:
--   The Seg J construction uses the v Word ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/JhMultSegCl.lean#L88-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/JhMultSegCl.lean#L88-L108

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_65.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentTermInjectiveStatement
import Definitions.hex_5f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorProductDeterminesFactorClassesStatement
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_73.hex_65.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_JhMultSegCl
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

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

theorem PositivityTheory.Groth.SegJ.vWord_ne (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (Δ : Segment k) (S : Finset (Fin Δ.len))
    (hS : S ∈ vSets Δ) (hne : S ≠ ∅) : vWord Δ S ≠ List.ofFn Δ.term := by sorry

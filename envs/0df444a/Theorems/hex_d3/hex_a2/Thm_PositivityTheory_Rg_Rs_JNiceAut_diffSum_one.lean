-- Prove2me | Theorems.hex_d3.hex_a2.Thm_PositivityTheory_Rg_Rs_JNiceAut_diffSum_one
-- name    : PositivityTheory.Rg.Rs.JNiceAut.diffSum_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:32:18.640533+00:00
-- url     : https://prove2.me/theorems/d3a23773-c1c0-5d4a-a9c2-a137528057c7
-- title:
--   JNice Aut: diff Sum one
-- statement:
--   The JNice Aut construction uses the diff Sum one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/AutomorphicLipschitz/NiceAut.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/AutomorphicLipschitz/NiceAut.lean#L20-L23

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_cf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLeftInvariantOfIsAutForm
import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenLevel
import Definitions.hex_c5.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchLieDerivativeExists
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Definitions.hex_46.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_AutomorphicLipschitz_NiceAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology Set
open GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JNiceAut
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
omit [IsTotallyComplex E]

theorem PositivityTheory.Rg.Rs.JNiceAut.diffSum_one (ψ : AdelicGLn.AdelicGL E N → ℂ) (x : AdelicGLn.AdelicGL E N) (Y : ArchMatrix E N) :
    diffSum ψ x (fun _ : Fin 1 => Y) = ψ (x * CuspidalSpectrum.archExp Y) - ψ x := by sorry

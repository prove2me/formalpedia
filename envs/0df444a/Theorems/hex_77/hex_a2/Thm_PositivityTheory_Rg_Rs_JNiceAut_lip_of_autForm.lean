-- Prove2me | Theorems.hex_77.hex_a2.Thm_PositivityTheory_Rg_Rs_JNiceAut_lip_of_autForm
-- name    : PositivityTheory.Rg.Rs.JNiceAut.lip_of_autForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:33:34.884294+00:00
-- url     : https://prove2.me/theorems/77a2fac7-852e-5f6f-b840-f4a33d6bd2e4
-- title:
--   JNice Aut: lip of aut Form
-- statement:
--   The JNice Aut construction uses the lip of aut Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/AutomorphicLipschitz/NiceAut.lean#L25-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/AutomorphicLipschitz/NiceAut.lean#L25-L81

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

theorem PositivityTheory.Rg.Rs.JNiceAut.lip_of_autForm (φ : Sm E N) (hφ : IsAutForm φ) (R : ℝ) :
    ∃ (Q₀ : Set (AdelicGLn.AdelicGL E N)) (C : ℝ), IsCompact Q₀ ∧ 0 ≤ C ∧
      ∀ g (Y : ArchMatrix E N) (M : ℝ), Y * Y = 0 → ‖Y‖ ≤ R → (∀ q ∈ Q₀, ‖φ.1 (g * q)‖ ≤ M) →
        ‖φ.1 (g * CuspidalSpectrum.archExp Y) - φ.1 g‖ ≤ C * ‖Y‖ * M := by sorry

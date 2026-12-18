-- Prove2me | Theorems.hex_97.hex_cb.Thm_PositivityTheory_Rg_BcB_F_B3_PTop_hW_frame
-- name    : PositivityTheory.Rg.BcB.F.B3.PTop.hW_frame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:08:08.955552+00:00
-- url     : https://prove2.me/theorems/97cb313a-8183-59f6-a759-ef5c27076a60
-- title:
--   PTop: h W frame
-- statement:
--   The PTop construction uses the h W frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/WordFrameBounds/FrameBoundOf.lean#L171-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/WordFrameBounds/FrameBoundOf.lean#L171-L234

import Definitions.hex_b0.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_WordFrameBounds_WordIdAt
import Definitions.hex_0a.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_ImportsAlt
import Definitions.hex_19.hex_c0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_WdValAppend
import Definitions.hex_c1.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_UnitaryAdjointHolds
import Definitions.hex_18.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupG
import Definitions.hex_2f.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HermitianConvolution_NontrivInfPf
import Definitions.hex_7a.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingWordOf
import Definitions.hex_c8.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_WordFrameBounds_FrameBoundOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c5.hex_78.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B3
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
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
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcN.F2
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.B3
attribute [local instance] borelG borelF borelA GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory.Rg.BcB.F.B3.PTop
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {hR : Rd.ReadLimit} {π : Submodule ℂ (UA E n → ℂ)} {S T : Finset (Pl E)} {F₀ : Frame0 hR π S}
  (F : RunFrame F₀ T)

theorem PositivityTheory.Rg.BcB.F.B3.PTop.hW_frame (hE : GlobalTheory.BCT.Unr E) (hS : F.Struct) [Nontrivial (InfinitePlace E)] (hw : WordIdAt F)
    (J : Type) [Fintype J] (c : J → ℂ) (w : J → List (F.Γ × Bool)) :
    ∃ t : F₀.C.ι → ℕ → ℂ,
      (∀ k, 1 ≤ k → ∑ f : Fin k → J, (∏ i, c (f i)) *
        LinearMap.trace ℂ _ ((F.R.u ^ k * wdVal (fun x => F.R.op (F.ug x)) (List.ofFn fun i => w (f i)).flatten :
          EuclideanSpace ℂ (Fin F.R.d) →L[ℂ] EuclideanSpace ℂ (Fin F.R.d)) :
          EuclideanSpace ℂ (Fin F.R.d) →ₗ[ℂ] EuclideanSpace ℂ (Fin F.R.d)) = ∑ s, t s k) ∧
      ∀ s, ∃ (C : ℝ) (N : ℕ), ∀ k, 1 ≤ k →
        ‖t s k‖ ≤ C * (1 + k) ^ N * ‖((F.β s).op ^ F.m * ∑ j, c j • wdVal (fun x => (F.g x s).op) (w j)) ^ k‖ := by sorry

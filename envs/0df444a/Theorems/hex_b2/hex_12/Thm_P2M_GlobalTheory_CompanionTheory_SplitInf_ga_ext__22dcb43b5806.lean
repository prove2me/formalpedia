-- Prove2me | Theorems.hex_b2.hex_12.Thm_P2M_GlobalTheory_CompanionTheory_SplitInf_ga_ext__22dcb43b5806
-- name    : P2M_GlobalTheory_CompanionTheory_SplitInf_ga_ext__22dcb43b5806
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:35:36.609271+00:00
-- url     : https://prove2.me/theorems/b212237b-4482-55f0-8e72-90ff8aa84ca6
-- title:
--   P2 M Global Theory Companion Theory Split Inf ga ext  22dcb43b5806: P2 M Global Theory Companion Theory Split Inf ga ext  22dcb43b5806
-- statement:
--   The P2 M Global Theory Companion Theory Split Inf ga ext  22dcb43b5806 construction uses the P2 M Global Theory Companion Theory Split Inf ga ext  22dcb43b5806 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCornerGL.lean#L127-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCornerGL.lean#L127-L131

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_d3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCornerGL
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitInf
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_SplitInf_ga_ext__22dcb43b5806 {g h : GA E n} (h1 : ∀ w, GeneralLinearGroup.map (cV w) g = GeneralLinearGroup.map (cV w) h)
    (h2 : GeneralLinearGroup.map (pFin E) g = GeneralLinearGroup.map (pFin E) h) : g = h := by sorry

alias «GlobalTheory».«CompanionTheory».«SplitInf».«ga_ext'» := P2M_GlobalTheory_CompanionTheory_SplitInf_ga_ext__22dcb43b5806

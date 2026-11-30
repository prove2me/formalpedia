-- Prove2me | Theorems.hex_b8.hex_5c.Thm_GlobalTheory_CompanionTheory_SplitInf_embInf_comm
-- name    : GlobalTheory.CompanionTheory.SplitInf.embInf_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:24:44.689933+00:00
-- url     : https://prove2.me/theorems/b85c7ddb-6183-55c1-8a1d-5d59968ecd73
-- title:
--   Split Inf: emb Inf comm
-- statement:
--   The Split Inf construction uses the emb Inf comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCornerGL.lean#L203-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCornerGL.lean#L203-L213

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

theorem GlobalTheory.CompanionTheory.SplitInf.embInf_comm (v : InfinitePlace E) (y : GL (Fin n) ℂ) (k : GA E n)
    (hk : k ∈ (GeneralLinearGroup.map (n := Fin n) (cV (E := E) v)).ker) : embInf n v y * k = k * embInf n v y := by sorry

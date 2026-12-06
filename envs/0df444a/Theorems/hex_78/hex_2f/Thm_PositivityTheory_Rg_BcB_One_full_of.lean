-- Prove2me | Theorems.hex_78.hex_2f.Thm_PositivityTheory_Rg_BcB_One_full_of
-- name    : PositivityTheory.Rg.BcB.One.full_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:16:52.572489+00:00
-- url     : https://prove2.me/theorems/782fd7d7-9cf6-57cf-9326-071679afd931
-- title:
--   One: full of
-- statement:
--   The One construction uses the full of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/FieldNOf.lean#L37-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/FieldNOf.lean#L37-L49

import Mathlib
import Definitions.hex_72.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_SplitSatPre
import Definitions.hex_87.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_FieldNOf
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB.F
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.One
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem PositivityTheory.Rg.BcB.One.full_of (h : RunFin) (hE : Unr E) (hn : 1 ≤ n) (π : Submodule ℂ (UA E n → ℂ)) (hπ : IsAutRepU π)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (hS : S.card ≤ 1) :
    ∃ D : Pre E n, Full π D ∧ ∀ w ∈ S, IsSplitAt w → D.SplitAt π w := by sorry

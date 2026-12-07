-- Prove2me | Theorems.hex_b9.hex_52.Thm_GlobalTheory_FinPl_CharNontriv_exists_psiV_ne_one
-- name    : GlobalTheory.FinPl.CharNontriv.exists_psiV_ne_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:10:24.443438+00:00
-- url     : https://prove2.me/theorems/b952186a-0a78-5de8-95e5-4d76dc5208ef
-- title:
--   Char Nontriv: exists psi V ne one
-- statement:
--   The Char Nontriv construction uses the exists psi V ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAdelicTraceCharacterSplitSectionNeOne.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAdelicTraceCharacterSplitSectionNeOne.lean#L11-L25

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_9d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiVNeOneOfTrace
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdelicTraceCharacterSplitSectionNeOne
import Theorems.hex_73.hex_5e.Thm_GlobalTheory_StdCharTotReal_exists_psiV_ne_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open IsDedekindDomain
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.CharNontriv

theorem GlobalTheory.FinPl.CharNontriv.exists_psiV_ne_one (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1))
    (v : HeightOneSpectrum (𝓞 D.host.F)) : ∃ y, ψ (pairA D.host.F 0 (singleV D.host.F v y)) ≠ 1 := by sorry

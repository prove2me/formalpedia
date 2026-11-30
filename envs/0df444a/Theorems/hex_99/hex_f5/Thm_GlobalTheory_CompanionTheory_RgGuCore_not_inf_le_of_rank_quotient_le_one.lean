-- Prove2me | Theorems.hex_99.hex_f5.Thm_GlobalTheory_CompanionTheory_RgGuCore_not_inf_le_of_rank_quotient_le_one
-- name    : GlobalTheory.CompanionTheory.RgGuCore.not_inf_le_of_rank_quotient_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:44:15.265229+00:00
-- url     : https://prove2.me/theorems/99f51a66-4ed2-5dbe-b926-59be244a7b97
-- title:
--   Rg Gu Core: not inf le of rank quotient le one
-- statement:
--   The Rg Gu Core construction uses the not inf le of rank quotient le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfNotInCodimOneSubmodule.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfNotInCodimOneSubmodule.lean#L8-L37

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_e2.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfNotInCodimOneSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgGuCore

theorem GlobalTheory.CompanionTheory.RgGuCore.not_inf_le_of_rank_quotient_le_one {V : Type} [AddCommGroup V] [Module ℂ V]
    (T A C : Submodule ℂ V) (hT : Module.rank ℂ (V ⧸ T) ≤ 1)
    (hmod : (A ⊔ C) ⊓ T ≤ A ⊓ T ⊔ C ⊓ T) (hA : ¬ A ≤ T) (hC : ¬ C ≤ T) :
    ¬ A ⊓ C ≤ T := by sorry

-- Prove2me | Theorems.hex_5e.hex_04.Thm_GlobalTheory_CompanionTheory_LeibOrd_ses_of_mext
-- name    : GlobalTheory.CompanionTheory.LeibOrd.ses_of_mext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:23:30.853108+00:00
-- url     : https://prove2.me/theorems/5e04bab5-ab12-57a5-a26c-5df15ba0c67d
-- title:
--   Leib Ord: ses of mext
-- statement:
--   The Leib Ord construction uses the ses of mext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicExtensionExact.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicExtensionExact.lean#L66-L69

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_00.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicExtensionExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd

theorem GlobalTheory.CompanionTheory.LeibOrd.ses_of_mext (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) (A B C : MRep k n) : MExt A B C → Ses A.ρ B.ρ C.ρ := by sorry

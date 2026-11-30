-- Prove2me | Theorems.hex_75.hex_9d.Thm_GlobalTheory_CompanionTheory_WedgeSupport_finSupp_of_mul
-- name    : GlobalTheory.CompanionTheory.WedgeSupport.finSupp_of_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:30:59.314816+00:00
-- url     : https://prove2.me/theorems/759dda85-ba99-5145-a55d-5cbcd1f0c412
-- title:
--   Wedge Support: fin Supp of mul
-- statement:
--   The Wedge Support construction uses the fin Supp of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfSize.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfSize.lean#L56-L63

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_72.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WedgeSupport

theorem GlobalTheory.CompanionTheory.WedgeSupport.finSupp_of_mul : MulF → MulI → SzFin → FinSupp := by sorry

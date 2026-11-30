-- Prove2me | Theorems.hex_5c.hex_b2.Thm_GlobalTheory_CompanionTheory_LocVan_Frame_twNorm_thC
-- name    : GlobalTheory.CompanionTheory.LocVan.Frame.twNorm_thC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:20:42.391276+00:00
-- url     : https://prove2.me/theorems/5cb217b9-a92c-5d14-a02b-a5bfa3ff77f4
-- title:
--   Frame: tw Norm th C
-- statement:
--   The Frame construction uses the tw Norm th C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L82-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L82-L83

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_64.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBasisDiagonalTwistedCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Frame
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LocVan.Frame.twNorm_thC (d : GL (Fin n) ℂ) : twNorm (thC n) 2 d = d * thC n d := by sorry

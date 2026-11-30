-- Prove2me | Theorems.hex_78.hex_e9.Thm_GlobalTheory_CompanionTheory_LocVan_Frame_conj_entry
-- name    : GlobalTheory.CompanionTheory.LocVan.Frame.conj_entry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:03:14.252849+00:00
-- url     : https://prove2.me/theorems/78e9f222-9839-542c-b95f-6e32e67ea2fe
-- title:
--   Frame: conj entry
-- statement:
--   The Frame construction uses the conj entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L202-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L202-L206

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

theorem GlobalTheory.CompanionTheory.LocVan.Frame.conj_entry (P : GL (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    ((P⁻¹ : GL (Fin n) ℂ).val * X * P.val) i i =
      ((P⁻¹ : GL (Fin n) ℂ).val *ᵥ (X *ᵥ (P.val *ᵥ Pi.single i 1))) i := by sorry

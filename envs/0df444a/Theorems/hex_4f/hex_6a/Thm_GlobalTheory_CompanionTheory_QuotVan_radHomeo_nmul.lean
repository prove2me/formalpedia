-- Prove2me | Theorems.hex_4f.hex_6a.Thm_GlobalTheory_CompanionTheory_QuotVan_radHomeo_nmul
-- name    : GlobalTheory.CompanionTheory.QuotVan.radHomeo_nmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:51.516321+00:00
-- url     : https://prove2.me/theorems/4f6ae0f0-67aa-5b5f-955f-e13fbb8a172b
-- title:
--   Quot Van: rad Homeo nmul
-- statement:
--   The Quot Van construction uses the rad Homeo nmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulVecMemUniRad.lean#L130-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulVecMemUniRad.lean#L130-L134

import Mathlib
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
import Definitions.hex_06.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMemUniRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotVan
variable {n : ℕ} {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}

theorem GlobalTheory.CompanionTheory.QuotVan.radHomeo_nmul (hW : W₁ ≤ W₂) (A X : nilrad W₁ W₂) :
    radHomeo hW (GlobalTheory.CompanionTheory.LocVan.nmul hW A X) = radHomeo hW A * radHomeo hW X := by sorry

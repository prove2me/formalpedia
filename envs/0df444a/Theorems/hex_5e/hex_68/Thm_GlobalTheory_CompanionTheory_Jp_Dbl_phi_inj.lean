-- Prove2me | Theorems.hex_5e.hex_68.Thm_GlobalTheory_CompanionTheory_Jp_Dbl_phi_inj
-- name    : GlobalTheory.CompanionTheory.Jp.Dbl.phi_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:53:05.605628+00:00
-- url     : https://prove2.me/theorems/5e6807c9-318d-5d2c-bcc8-d7a76c081fa5
-- title:
--   Dbl: phi inj
-- statement:
--   The Dbl construction uses the phi inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicDoubleCosetOfEqualCorank.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicDoubleCosetOfEqualCorank.lean#L126-L133

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_73.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicDoubleCosetOfEqualCorank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Dbl
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k V]
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Jp.Dbl.phi_inj (g : GL (Ix n) k) : Function.Injective (phi g) := by sorry

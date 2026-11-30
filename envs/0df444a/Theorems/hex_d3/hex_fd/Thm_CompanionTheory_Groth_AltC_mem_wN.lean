-- Prove2me | Theorems.hex_d3.hex_fd.Thm_CompanionTheory_Groth_AltC_mem_wN
-- name    : CompanionTheory.Groth.AltC.mem_wN
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:27:04.14736+00:00
-- url     : https://prove2.me/theorems/d3fd5060-1920-5b5f-9b85-a0ca836893c2
-- title:
--   Alt C: mem w N
-- statement:
--   The Alt C construction uses the mem w N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/AltComb.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/AltComb.lean#L101-L103

import Mathlib
import Definitions.hex_55.hex_cd.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskyCosets_Imports
import Definitions.hex_c6.hex_f3.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_AltComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Zc.Cos
open CompanionTheory CompanionTheory.Groth CompanionTheory.Groth.AltC

theorem CompanionTheory.Groth.AltC.mem_wN {L x : ℕ} {T : Finset ℕ} : x ∈ wN L T ↔ x < L := by sorry

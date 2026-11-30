-- Prove2me | Theorems.hex_a9.hex_12.Thm_P2M_GlobalTheory_T_exists_approx_mod_powers__8ef263c10ed7
-- name    : P2M_GlobalTheory_T_exists_approx_mod_powers__8ef263c10ed7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:32:35.162799+00:00
-- url     : https://prove2.me/theorems/a9120a0c-63f3-5328-89a0-18e7c59a3288
-- title:
--   P2 M Global Theory T exists approx mod powers  8ef263c10ed7: P2 M Global Theory T exists approx mod powers  8ef263c10ed7
-- statement:
--   The P2 M Global Theory T exists approx mod powers  8ef263c10ed7 construction uses the P2 M Global Theory T exists approx mod powers  8ef263c10ed7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsApproxModPowersStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsApproxModPowersStatement.lean#L7-L8

import Mathlib
import Definitions.hex_85.hex_68.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsApproxModPowers
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsApproxModPowersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_approx_mod_powers__8ef263c10ed7 : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (y : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F), 0 < p → (∀ v, y v ≠ 0) → ∃ x : F, x ≠ 0 ∧ ∀ v ∈ S, ∃ r : v.adicCompletion F, algebraMap F (v.adicCompletion F) x = y v * r ^ p := by sorry

alias «GlobalTheory».«T».«exists_approx_mod_powers'» := P2M_GlobalTheory_T_exists_approx_mod_powers__8ef263c10ed7

-- Prove2me | Theorems.hex_d0.hex_0a.Thm_GlobalTheory_T_ainf_quot_fontaineXi_pow_torsionFree_separated
-- name    : GlobalTheory.T.ainf_quot_fontaineXi_pow_torsionFree_separated
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:35:03.412152+00:00
-- url     : https://prove2.me/theorems/d00aa730-c951-5f94-a3de-57d5bab54ded
-- title:
--   T: ainf quot fontaine Xi pow torsion Free separated
-- statement:
--   The T construction uses the ainf quot fontaine Xi pow torsion Free separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AinfQuotFontaineXiPowTorsionFreeSeparatedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AinfQuotFontaineXiPowTorsionFreeSeparatedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_36.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfQuotFontaineXiPowTorsionFreeSeparated
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfQuotFontaineXiPowTorsionFreeSeparatedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ainf_quot_fontaineXi_pow_torsionFree_separated : ∀ (l : ℕ) [Fact l.Prime] (e : Per.Fl l), IsEps e → ∀ n : ℕ, (∀ a : Per.Ainf l, xi e ^ n ∣ ((l : ℕ) : Per.Ainf l) * a → xi e ^ n ∣ a) ∧ ∀ a : Per.Ainf l, (∀ k : ℕ, ∃ b : Per.Ainf l, xi e ^ n ∣ a - ((l : ℕ) : Per.Ainf l) ^ k * b) → xi e ^ n ∣ a := by sorry

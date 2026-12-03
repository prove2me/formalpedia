-- Prove2me | Theorems.hex_6e.hex_76.Thm_GlobalTheory_MemLoc_ainf_quot_xi_pow_torsionFree_sep
-- name    : GlobalTheory.MemLoc.ainf_quot_xi_pow_torsionFree_sep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:32:05.360513+00:00
-- url     : https://prove2.me/theorems/6e7674c1-feac-5771-a671-6a7097040279
-- title:
--   Mem Loc: ainf quot xi pow torsion Free sep
-- statement:
--   The Mem Loc construction uses the ainf quot xi pow torsion Free sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AinfQuotFontaineXiPowTorsionFreeSeparated.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AinfQuotFontaineXiPowTorsionFreeSeparated.lean#L42-L53

import Mathlib
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_36.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfQuotFontaineXiPowTorsionFreeSeparated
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
open GlobalTheory GlobalTheory.MemLoc

theorem GlobalTheory.MemLoc.ainf_quot_xi_pow_torsionFree_sep : ∀ (l : ℕ) [Fact l.Prime] (e : Per.Fl l), IsEps e → ∀ n : ℕ, (∀ a : Per.Ainf l, xi e ^ n ∣ ((l : ℕ) : Per.Ainf l) * a → xi e ^ n ∣ a) ∧ ∀ a : Per.Ainf l, (∀ k : ℕ, ∃ b : Per.Ainf l, xi e ^ n ∣ a - ((l : ℕ) : Per.Ainf l) ^ k * b) → xi e ^ n ∣ a := by sorry

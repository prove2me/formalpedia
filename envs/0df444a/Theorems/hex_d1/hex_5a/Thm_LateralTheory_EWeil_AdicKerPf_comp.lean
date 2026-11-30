-- Prove2me | Theorems.hex_d1.hex_5a.Thm_LateralTheory_EWeil_AdicKerPf_comp
-- name    : LateralTheory.EWeil.AdicKerPf.comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:13.562392+00:00
-- url     : https://prove2.me/theorems/d15a5b35-aa4c-4957-9e2f-6a76841c612e
-- title:
--   Adic Ker Pf: comp
-- statement:
--   The Adic Ker Pf construction uses the comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicKerPf.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicKerPf.lean#L10-L21

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Definitions.hex_39.hex_a2.Def_Development_EtaleCohomology_WeilConjectures_AdicKerPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite GlobalTheory.EtC LateralTheory.KummerTheory
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AdicKerPf

theorem LateralTheory.EWeil.AdicKerPf.comp (hA : A11) {l : ℕ} [Fact l.Prime] {E : Spc} {n i : ℤ} (y : Hl l E n i) (M m : ℕ) (h : m ≤ M) :
    red (l ^ M) (l ^ m) E n i (y.1 M) = y.1 m := by sorry

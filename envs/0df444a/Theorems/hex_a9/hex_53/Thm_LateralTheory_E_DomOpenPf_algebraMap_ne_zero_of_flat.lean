-- Prove2me | Theorems.hex_a9.hex_53.Thm_LateralTheory_E_DomOpenPf_algebraMap_ne_zero_of_flat
-- name    : LateralTheory.E.DomOpenPf.algebraMap_ne_zero_of_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:57:45.251421+00:00
-- url     : https://prove2.me/theorems/a9533100-c51c-439a-87dd-326d5a806864
-- title:
--   Dom Open Pf: algebra Map ne zero of flat
-- statement:
--   The Dom Open Pf construction uses the algebra Map ne zero of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DomOpenPf.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DomOpenPf.lean#L37-L43

import Definitions.hex_b2.hex_c0.Def_Development_EtaleCohomology_EtaleSheaves_EtAICPf
import Definitions.hex_02.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_DomOpenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.DomOpenPf

theorem LateralTheory.E.DomOpenPf.algebraMap_ne_zero_of_flat (T D : Type) [CommRing T] [IsDomain T] [CommRing D] [Nontrivial D]
    [Algebra T D] [Module.Flat T D] {s : T} (hs : s ≠ 0) : algebraMap T D s ≠ 0 := by sorry

-- Prove2me | Theorems.hex_a8.hex_9b.Thm_LateralTheory_E_LCMapPf_fibS_mem
-- name    : LateralTheory.E.LCMapPf.fibS_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:57:55.757668+00:00
-- url     : https://prove2.me/theorems/a89b1c55-6195-5a20-9ed4-3ede6b740869
-- title:
--   LCMap Pf: fib S mem
-- statement:
--   The LCMap Pf construction uses the fib S mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCMapPf.lean#L122-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCMapPf.lean#L122-L135

import Definitions.hex_83.hex_53.Def_Development_EtaleCohomology_EtaleSheaves_LocallyConstantH0
import Definitions.hex_15.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_LCMapPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LCMapPf

theorem LateralTheory.E.LCMapPf.fibS_mem (B : Type) [CommRing B] {Y : Type} (φ : LocallyConstant (PrimeSpectrum B) Y) :
    fibS B φ ∈ Scheme.etaleTopology (Spec (CommRingCat.of B)) := by sorry

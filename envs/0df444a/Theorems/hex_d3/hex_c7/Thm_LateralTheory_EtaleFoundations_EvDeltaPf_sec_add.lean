-- Prove2me | Theorems.hex_d3.hex_c7.Thm_LateralTheory_EtaleFoundations_EvDeltaPf_sec_add
-- name    : LateralTheory.EtaleFoundations.EvDeltaPf.sec_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:20:29.243083+00:00
-- url     : https://prove2.me/theorems/d3c72896-0140-5204-8a77-bd2a7bcc66c6
-- title:
--   Ev Delta Pf: sec add
-- statement:
--   The Ev Delta Pf construction uses the sec add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleChainCochainEvalDifferentialFormulaHolds.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleChainCochainEvalDifferentialFormulaHolds.lean#L45-L46

import Definitions.hex_19.hex_e9.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationCoboundaryFormula
import Definitions.hex_c0.hex_f2.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainEvalDifferentialFormulaHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EvDeltaPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.EvDeltaPf.sec_add {F G : Shv R} (f g : F ⟶ G) (U : Scheme.{0}) (x : Sec F U) : Sec.map (f + g) x = Sec.map f x + Sec.map g x := by sorry

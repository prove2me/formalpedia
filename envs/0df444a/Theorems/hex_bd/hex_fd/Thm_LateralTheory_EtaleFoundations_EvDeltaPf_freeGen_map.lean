-- Prove2me | Theorems.hex_bd.hex_fd.Thm_LateralTheory_EtaleFoundations_EvDeltaPf_freeGen_map
-- name    : LateralTheory.EtaleFoundations.EvDeltaPf.freeGen_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:20:33.53363+00:00
-- url     : https://prove2.me/theorems/bdfdfeff-17c5-5701-bc05-78a11a988ab8
-- title:
--   Ev Delta Pf: free Gen map
-- statement:
--   The Ev Delta Pf construction uses the free Gen map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleChainCochainEvalDifferentialFormulaHolds.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleChainCochainEvalDifferentialFormulaHolds.lean#L21-L29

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
variable (R)

theorem LateralTheory.EtaleFoundations.EvDeltaPf.freeGen_map {P Q : PSh} (f : P ⟶ Q) (U : Scheme.{0}) (x : P.obj (op U)) : Sec.map ((free R).map f) (freeGen R P U x) = freeGen R Q U (f.app (op U) x) := by sorry

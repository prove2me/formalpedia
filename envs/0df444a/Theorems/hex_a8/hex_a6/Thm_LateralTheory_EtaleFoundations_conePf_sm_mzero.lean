-- Prove2me | Theorems.hex_a8.hex_a6.Thm_LateralTheory_EtaleFoundations_conePf_sm_mzero
-- name    : LateralTheory.EtaleFoundations.conePf.sm_mzero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:47.960987+00:00
-- url     : https://prove2.me/theorems/a8a61fe7-fe56-47f9-8818-b14b8630b7a8
-- title:
--   cone Pf: sm mzero
-- statement:
--   The cone Pf construction uses the sm mzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L32-L33

import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_95.hex_1a.Def_Development_EtaleCohomology_TateTwists_conePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.conePf
noncomputable section
open scoped TensorProduct DirectSum
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.conePf.sm_mzero {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} : Sec.map φ (0 : Sec F U) = 0 := by sorry

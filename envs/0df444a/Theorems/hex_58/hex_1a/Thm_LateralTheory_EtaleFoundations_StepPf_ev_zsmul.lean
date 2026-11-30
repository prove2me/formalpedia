-- Prove2me | Theorems.hex_58.hex_1a.Thm_LateralTheory_EtaleFoundations_StepPf_ev_zsmul
-- name    : LateralTheory.EtaleFoundations.StepPf.ev_zsmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:57:11.041501+00:00
-- url     : https://prove2.me/theorems/581a539e-390f-5c10-b887-4ac2a3d738f2
-- title:
--   Step Pf: ev zsmul
-- statement:
--   The Step Pf construction uses the ev zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/StepPf.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/StepPf.lean#L29-L29

import Definitions.hex_3a.hex_a4.Def_Development_EtaleCohomology_TateTwists_TensorVanishing
import Definitions.hex_7d.hex_65.Def_Development_EtaleCohomology_TateTwists_StepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.StepPf
open LateralTheory.EtaleFoundations.stairPf
variable {R : Type} [CommRing R] {C J T : Cx R}

theorem LateralTheory.EtaleFoundations.StepPf.ev_zsmul {U : Scheme.{0}} {w : ℤ} (c : ℤ) (f : Tens C J U w) (q : Ix w) : (c • f) q = c • f q := by sorry

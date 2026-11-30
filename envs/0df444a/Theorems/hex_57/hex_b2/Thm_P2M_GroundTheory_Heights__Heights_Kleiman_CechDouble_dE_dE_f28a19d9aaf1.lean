-- Prove2me | Theorems.hex_57.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechDouble_dE_dE_f28a19d9aaf1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CechDouble_dE_dE_f28a19d9aaf1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T07:53:41.235147+00:00
-- url     : https://prove2.me/theorems/57b2b3f5-2e5e-434b-8ce4-56605c041fb8
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cech Double d E d E f28a19d9aaf1: P2 M Ground Theory Heights  Heights Kleiman Cech Double d E d E f28a19d9aaf1
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cech Double d E d E f28a19d9aaf1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Cech Double d E d E f28a19d9aaf1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCechDouble.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCechDouble.lean#L26-L27

import Mathlib
import Definitions.hex_47.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechDoubleSt
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_69.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDoubleStair
import Definitions.hex_3c.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDouble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
noncomputable section
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.CechDouble
open Cech
variable {S : Type u} [CommRing S] {E : Type v} [AddCommGroup E] [Module S E] {m : ℕ} {U : Finset (Fin m)}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CechDouble_dE_dE_f28a19d9aaf1 (p : ℕ) (s : Cochain (fun _ : Cell U => E) p) : dE S E U (p + 1) (dE S E U p s) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CechDouble».«dE_dE» := P2M_GroundTheory_Heights__Heights_Kleiman_CechDouble_dE_dE_f28a19d9aaf1

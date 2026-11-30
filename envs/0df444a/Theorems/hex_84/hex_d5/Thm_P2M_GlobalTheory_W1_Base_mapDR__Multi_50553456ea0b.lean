-- Prove2me | Theorems.hex_84.hex_d5.Thm_P2M_GlobalTheory_W1_Base_mapDR__Multi_50553456ea0b
-- name    : P2M_GlobalTheory_W1_Base_mapDR__Multi_50553456ea0b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:12.148002+00:00
-- url     : https://prove2.me/theorems/84d51f7f-47bb-5e31-9dd8-62a43bed42e5
-- title:
--   P2 M Global Theory W1 Base map DR  Multi 50553456ea0b: P2 M Global Theory W1 Base map DR  Multi 50553456ea0b
-- statement:
--   The P2 M Global Theory W1 Base map DR  Multi 50553456ea0b construction uses the P2 M Global Theory W1 Base map DR  Multi 50553456ea0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormsBaseChange.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormsBaseChange.lean#L12-L18

import Mathlib
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KaehlerOneFormsToExtensionDeRhamMulSelf
import Definitions.hex_e4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.W1 GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.W1 GlobalTheory.W1.Base
variable (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]

theorem P2M_GlobalTheory_W1_Base_mapDR__Multi_50553456ea0b (n : ℕ) (v : Fin n → Ω[K⁄k]) :
    mapDR k K L (ExteriorAlgebra.ιMulti K n v) =
      ExteriorAlgebra.ιMulti L n (fun i => KaehlerDifferential.map k k K L (v i)) := by sorry

alias «GlobalTheory».«W1».«Base».«mapDR_ιMulti» := P2M_GlobalTheory_W1_Base_mapDR__Multi_50553456ea0b

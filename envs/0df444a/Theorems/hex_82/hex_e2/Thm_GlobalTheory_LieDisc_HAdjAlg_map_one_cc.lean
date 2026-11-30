-- Prove2me | Theorems.hex_82.hex_e2.Thm_GlobalTheory_LieDisc_HAdjAlg_map_one_cc
-- name    : GlobalTheory.LieDisc.HAdjAlg.map_one_cc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:43:32.011941+00:00
-- url     : https://prove2.me/theorems/82e29835-3aa5-4f9a-8dfa-0b2e82c11037
-- title:
--   HAdj Alg: map one cc
-- statement:
--   The HAdj Alg construction uses the map one cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdjointProperties.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdjointProperties.lean#L26-L27

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_14.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieDisc GlobalTheory.LieDisc.HAdjAlg
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.LieDisc.HAdjAlg.map_one_cc : (1 : Matrix (Fin r) (Fin r) E).map cc = 1 := by sorry

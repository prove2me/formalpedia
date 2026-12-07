-- Prove2me | Theorems.hex_b6.hex_a1.Thm_GlobalTheory_SplitCoord_GamInv_gamS_21
-- name    : GlobalTheory.SplitCoord.GamInv.gamS_21
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:33:26.000861+00:00
-- url     : https://prove2.me/theorems/b6a12ff2-0141-59ce-b3d9-ba0d39239f94
-- title:
--   Gam Inv: gam S 21
-- statement:
--   The Gam Inv construction uses the gam S 21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetSplitCoordGamma.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetSplitCoordGamma.lean#L31-L32

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_5e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetSplitCoordGamma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.SplitCoord GlobalTheory.SplitCoord.GamInv
open GlobalTheory.SplitCoord

theorem GlobalTheory.SplitCoord.GamInv.gamS_21 {R : Type} [Ring R] {m : ℕ} (K : Matrix (Fin m) (Fin m) R)
    (a : Fin (GlobalTheory.IndLineGL.blk3 m 2)) (b : Fin (GlobalTheory.IndLineGL.blk3 m 1)) : gamS K ⟨2, a⟩ ⟨1, b⟩ = 0 := by sorry

attribute [defeq] GlobalTheory.SplitCoord.GamInv.gamS_21

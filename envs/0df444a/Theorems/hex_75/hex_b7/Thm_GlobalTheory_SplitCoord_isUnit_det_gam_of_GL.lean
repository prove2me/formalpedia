-- Prove2me | Theorems.hex_75.hex_b7.Thm_GlobalTheory_SplitCoord_isUnit_det_gam_of_GL
-- name    : GlobalTheory.SplitCoord.isUnit_det_gam_of_GL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:33:36.282898+00:00
-- url     : https://prove2.me/theorems/75b7a48d-900a-5911-b977-db589143cc3c
-- title:
--   Split Coord: is Unit det gam of GL
-- statement:
--   The Split Coord construction uses the is Unit det gam of GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetSplitCoordGamma.lean#L75-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetSplitCoordGamma.lean#L75-L77

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_5e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetSplitCoordGamma
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem GlobalTheory.SplitCoord.isUnit_det_gam_of_GL : ∀ (R : Type) [Field R] (m n : ℕ) (e : GlobalTheory.SplitCoord.Ix m ≃ Fin n) (K : GL (Fin m) R),
    IsUnit (GlobalTheory.SplitCoord.gam e (K : Matrix (Fin m) (Fin m) R)).det := by sorry

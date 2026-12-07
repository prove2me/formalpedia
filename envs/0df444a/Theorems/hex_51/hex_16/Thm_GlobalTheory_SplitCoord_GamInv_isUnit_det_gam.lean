-- Prove2me | Theorems.hex_51.hex_16.Thm_GlobalTheory_SplitCoord_GamInv_isUnit_det_gam
-- name    : GlobalTheory.SplitCoord.GamInv.isUnit_det_gam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:33:46.524649+00:00
-- url     : https://prove2.me/theorems/5116b6ca-001b-55c0-9998-daf2c92713b6
-- title:
--   Gam Inv: is Unit det gam
-- statement:
--   The Gam Inv construction uses the is Unit det gam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetSplitCoordGamma.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetSplitCoordGamma.lean#L65-L71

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
open GlobalTheory GlobalTheory.SplitCoord GlobalTheory.SplitCoord.GamInv
open GlobalTheory.SplitCoord
attribute [local instance] uniqueFirstBlockThree uniqueLastBlockThree

theorem GlobalTheory.SplitCoord.GamInv.isUnit_det_gam (R : Type) [Field R] (m n : ℕ) (e : Ix m ≃ Fin n) (K : GL (Fin m) R) :
    IsUnit (gam e (K : Matrix (Fin m) (Fin m) R)).det := by sorry

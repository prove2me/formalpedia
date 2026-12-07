-- Prove2me | Theorems.hex_a6.hex_26.Thm_GlobalTheory_JacBridge_Geom_colQ_mulVec
-- name    : GlobalTheory.JacBridge.Geom.colQ_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:22:17.246024+00:00
-- url     : https://prove2.me/theorems/a626d03f-1a40-5735-9695-ce3851c188e6
-- title:
--   Geom: col Q mul Vec
-- statement:
--   The Geom construction uses the col Q mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneLocalIdeleCharacterCompat.lean#L64-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneLocalIdeleCharacterCompat.lean#L64-L71

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
import Definitions.hex_fa.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptQ
import Definitions.hex_e2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryDeterminedBySplitImage
import Definitions.hex_5a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLocalIdeleCharacterCompat
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.JacBridge GlobalTheory.JacBridge.Geom
open GlobalTheory.EmbChart GlobalTheory.LeviAtPlace GlobalTheory.UnitaryInjAtPlace
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
variable (x y : Fin (n + 2) → R) (ι : Matrix (Fin (n + 2)) (Fin n) R)

theorem GlobalTheory.JacBridge.Geom.colQ_mulVec (c : Fin (n + 2) → R) :
    colQ x y ι *ᵥ c = c 0 • x + ι *ᵥ (fun j => c (mid j)) + c (Fin.last (n + 1)) • y := by sorry

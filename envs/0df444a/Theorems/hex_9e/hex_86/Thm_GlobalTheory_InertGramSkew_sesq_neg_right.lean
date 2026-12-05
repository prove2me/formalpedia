-- Prove2me | Theorems.hex_9e.hex_86.Thm_GlobalTheory_InertGramSkew_sesq_neg_right
-- name    : GlobalTheory.InertGramSkew.sesq_neg_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:14:14.942292+00:00
-- url     : https://prove2.me/theorems/9e867fdd-57c6-511c-93b0-262a16bf6b05
-- title:
--   Inert Gram Skew: sesq neg right
-- statement:
--   The Inert Gram Skew construction uses the sesq neg right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceUnramifiedSkewSpace.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceUnramifiedSkewSpace.lean#L37-L38

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XmApply
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Definitions.hex_35.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlaces
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceUnramifiedSkewSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.InertGramSkew
variable {L : Type} [Field L]
variable (σL : L →+* L) {n : ℕ} (J : Matrix (Fin n) (Fin n) L)

theorem GlobalTheory.InertGramSkew.sesq_neg_right (x y : Fin n → L) : sesq σL J x (-y) = -sesq σL J x y := by sorry

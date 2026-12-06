-- Prove2me | Theorems.hex_68.hex_d3.Thm_GlobalTheory_ThK_PlaneEv_ei_dH
-- name    : GlobalTheory.ThK.PlaneEv.ei_dH
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:27:26.747154+00:00
-- url     : https://prove2.me/theorems/68d313f3-a7ea-50c2-af10-67909f4654c0
-- title:
--   Plane Ev: ei d H
-- statement:
--   The Plane Ev construction uses the ei d H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergDerivativeExtension.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergDerivativeExtension.lean#L11-L25

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_c1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativeExtension
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv

theorem GlobalTheory.ThK.PlaneEv.ei_dH (F : Type) [Field F] [NumberField F] (n d d₁ : ℕ) (hd : d = d₁ + 2)
    (a b : Fin n × Fin d₁ → mixedEmbedding.mixedSpace F)
    (f g : SInf F (Fin n × Fin d)) (hg : ⇑g = dH (ins0 hd a) (ins0 hd b) ⇑f) :
    ⇑(ei F hd g) = dH a b ⇑(ei F hd f) := by sorry

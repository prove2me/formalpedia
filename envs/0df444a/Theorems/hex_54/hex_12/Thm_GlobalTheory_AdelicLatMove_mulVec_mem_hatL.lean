-- Prove2me | Theorems.hex_54.hex_12.Thm_GlobalTheory_AdelicLatMove_mulVec_mem_hatL
-- name    : GlobalTheory.AdelicLatMove.mulVec_mem_hatL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:38:19.244367+00:00
-- url     : https://prove2.me/theorems/54121b2f-a10e-4e42-b910-b7f14fc96f44
-- title:
--   Adelic Lat Move: mul Vec mem hat L
-- statement:
--   The Adelic Lat Move construction uses the mul Vec mem hat L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemLatOIffExistsActO.lean#L205-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemLatOIffExistsActO.lean#L205-L216

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.AdelicLatMove
variable {D : D7}

theorem GlobalTheory.AdelicLatMove.mulVec_mem_hatL {n : ℕ} (M : Matrix (Fin n) (Fin n) (EAf D))
    (Λ Λ' : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (β β' : GL (Fin n) (EAf D))
    (hβ : Formalism.L2.DIV.IsFrame β Λ) (hβ' : Formalism.L2.DIV.IsFrame β' Λ') (hM : β'.val = M * β.val)
    (x : Fin n → EAf D) (hx : x ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ) :
    M *ᵥ x ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ' := by sorry

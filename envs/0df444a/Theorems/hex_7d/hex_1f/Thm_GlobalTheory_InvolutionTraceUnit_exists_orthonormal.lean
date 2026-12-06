-- Prove2me | Theorems.hex_7d.hex_1f.Thm_GlobalTheory_InvolutionTraceUnit_exists_orthonormal
-- name    : GlobalTheory.InvolutionTraceUnit.exists_orthonormal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:38:41.68416+00:00
-- url     : https://prove2.me/theorems/7d1f35e0-fa38-5774-8606-be73b4aac72c
-- title:
--   Involution Trace Unit: exists orthonormal
-- statement:
--   The Involution Trace Unit construction uses the exists orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitLength.lean#L338-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitLength.lean#L338-L377

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_f1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitLength
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InvolutionTraceUnit
open Polynomial IsLocalRing

theorem GlobalTheory.InvolutionTraceUnit.exists_orthonormal {K : GlobalTheory.UnitLemma.UQ} (n : ℕ) (V : Type) [AddCommGroup V] [Module K.E V]
    [Module K.O V] [IsScalarTower K.O K.E V] [FiniteDimensional K.E V] (h : V → V → K.E)
    (ha : ∀ y y' z, h (y + y') z = h y z + h y' z) (hm : ∀ (a : K.E) y z, h (a • y) z = a * h y z)
    (hc : ∀ y z, h z y = K.c (h y z)) (hn : Module.finrank K.E V = n) (L : Submodule K.O V)
    (hfg : L.FG) (hspan : Submodule.span K.E (L : Set V) = ⊤)
    (hdual : ∀ y, y ∈ L ↔ ∀ z ∈ L, h y z ∈ (algebraMap K.O K.E).range) :
    ∃ v : Fin n → V, (∀ i, v i ∈ L) ∧ ∀ i j, h (v i) (v j) = if i = j then 1 else 0 := by sorry

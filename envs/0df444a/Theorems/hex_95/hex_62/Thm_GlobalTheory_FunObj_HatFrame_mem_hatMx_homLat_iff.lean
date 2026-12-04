-- Prove2me | Theorems.hex_95.hex_62.Thm_GlobalTheory_FunObj_HatFrame_mem_hatMx_homLat_iff
-- name    : GlobalTheory.FunObj.HatFrame.mem_hatMx_homLat_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:15:32.900819+00:00
-- url     : https://prove2.me/theorems/95621c07-8610-5a35-8acd-7d43ab9b3967
-- title:
--   Hat Frame: mem hat Mx hom Lat iff
-- statement:
--   The Hat Frame construction uses the mem hat Mx hom Lat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHatMxHomLatIff.lean#L286-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHatMxHomLatIff.lean#L286-L290

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.HatFrame
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.FunObj.HatFrame.mem_hatMx_homLat_iff : ∀ (D : D7) {m n : ℕ} (Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E)) (β : GL (Fin n) (Formalism.IndefR.Lev.EAf D)) (β' : GL (Fin m) (Formalism.IndefR.Lev.EAf D)), Formalism.L2.DIV.IsFrame β Λ → Formalism.L2.DIV.IsFrame β' Λ' → ∀ (𝔪 : Ideal (𝓞 D.host.E)) (z : Mx D m n), z ∈ GlobalTheory.ChiGrid.hatMx (𝔪 • GlobalTheory.ChiGrid.homLat Λ Λ') ↔ (∀ i j, infPart D (z i j) = 0) ∧ ∀ i j, ∃ s ∈ Formalism.L2.DIV.idS D.host.F 𝔪, (s : Formalism.IndefR.Lev.EAf D) = HMul.hMul (HMul.hMul (β'⁻¹).val (z.map (toEAf D))) β.val i j := by sorry

-- Prove2me | Theorems.hex_4d.hex_e4.Thm_GlobalTheory_UnrTate_memLocId_iff
-- name    : GlobalTheory.UnrTate.memLocId_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:25:37.248603+00:00
-- url     : https://prove2.me/theorems/4de455c8-8de4-5399-bb97-b44e45e0da56
-- title:
--   Unr Tate: mem Loc Id iff
-- statement:
--   The Unr Tate construction uses the mem Loc Id iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitIndicatorIntegralValue.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitIndicatorIntegralValue.lean#L28-L30

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealCountLeOrderStatement
import Definitions.hex_03.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalIdealOfCountLeOrderStatement
import Definitions.hex_c9.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpowStatement
import Definitions.hex_6c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderExistsUnitsStatement
import Definitions.hex_c0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralIndicatorGeometricStatement
import Definitions.hex_b7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitIndicatorIntegralValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.UnrTate
open Formalism.L2.Host (aboveF finite_aboveF)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnrTate.memLocId_iff (v : Pl F) {𝔞 : FractionalIdeal (𝓞 E)⁰ E} (h𝔞 : 𝔞 ≠ 0) (x : (Fv F v ⊗[F] E)ˣ) :
    (x : Fv F v ⊗[F] E) ∈ GlobalTheory.SnMass.locId v 𝔞 ↔ ∀ w ∈ aboveF (L := E) F v, FractionalIdeal.count E w 𝔞 ≤ ordAt v w x := by sorry

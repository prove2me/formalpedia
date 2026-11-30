-- Prove2me | Theorems.hex_70.hex_5d.Thm_GlobalTheory_Cusp_IsoFlag_mem_unip_iff
-- name    : GlobalTheory.Cusp.IsoFlag.mem_unip_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:36:47.008973+00:00
-- url     : https://prove2.me/theorems/705d22c7-19c8-4bcf-8444-cf34f618ba5a
-- title:
--   Iso Flag: mem unip iff
-- statement:
--   The Iso Flag construction uses the mem unip iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L463-L466
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L463-L466

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open GlobalTheory.Cusp.IsoFlag
variable {V : HSpace E} (𝔉 : IsoFlag V)
variable (hc : CMData F E) (R : Type) [CommRing R] [Algebra F R]
variable {𝔉 hc R} {g : HA R hc.sig V.gram}

theorem GlobalTheory.Cusp.IsoFlag.mem_unip_iff : g ∈ 𝔉.unip hc R ↔
    (∀ i : Fin 𝔉.k, ∀ x ∈ 𝔉.X i.succ, act hc V g (coordR V R x) - coordR V R x ∈ extSub (F := F) V R (𝔉.X i.castSucc)) ∧
      ∀ x ∈ perp V 𝔉.top, act hc V g (coordR V R x) - coordR V R x ∈ extSub (F := F) V R 𝔉.top := by sorry

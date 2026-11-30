-- Prove2me | Theorems.hex_c8.hex_d5.Thm_GlobalTheory_Cusp_IsoFlag_mem_unipRat
-- name    : GlobalTheory.Cusp.IsoFlag.mem_unipRat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:15:02.421158+00:00
-- url     : https://prove2.me/theorems/c8d58f9f-cb34-58d8-91d5-8160a2c0f103
-- title:
--   Iso Flag: mem unip Rat
-- statement:
--   The Iso Flag construction uses the mem unip Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L521-L524
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L521-L524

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
variable (𝔉 hc R)
variable {W : Submodule E V.V} (hW : IsIsotropic V W)
variable {𝔉 hc R} {R' : Type} [CommRing R'] [Algebra F R']

theorem GlobalTheory.Cusp.IsoFlag.mem_unipRat {γ : GRat hc V} : γ ∈ 𝔉.unipRat hc ↔
    (∀ i : Fin 𝔉.k, ∀ x ∈ 𝔉.X i.succ, ratAct hc V γ x - x ∈ 𝔉.X i.castSucc) ∧
      ∀ x ∈ perp V 𝔉.top, ratAct hc V γ x - x ∈ 𝔉.top := by sorry

-- Prove2me | Theorems.hex_c4.hex_75.Thm_GlobalTheory_Cusp_diagH_mem_trivOn
-- name    : GlobalTheory.Cusp.diagH_mem_trivOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:14:19.404381+00:00
-- url     : https://prove2.me/theorems/c4752425-8d62-577e-8f59-3f20cc213052
-- title:
--   Cusp: diag H mem triv On
-- statement:
--   The Cusp construction uses the diag H mem triv On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L377-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L377-L381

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
variable (hc : CMData F E) (V : HSpace E)
variable {hc V} (R : Type) [CommRing R] [Algebra F R] {A B W : Submodule E V.V} {γ : GRat hc V}
variable [Nontrivial R]

theorem GlobalTheory.Cusp.diagH_mem_trivOn (h : A ≤ B) :
    diagH hc.sig V.gram R γ ∈ trivOn hc V R A B ↔ ∀ x ∈ B, ratAct hc V γ x - x ∈ A := by sorry

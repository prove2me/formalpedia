-- Prove2me | Theorems.hex_81.hex_91.Thm_GlobalTheory_Cusp_coordR_mem_iff
-- name    : GlobalTheory.Cusp.coordR_mem_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:15:00.692484+00:00
-- url     : https://prove2.me/theorems/8191be43-d0a6-5fd1-8589-4053fb8b4b7f
-- title:
--   Cusp: coord R mem iff
-- statement:
--   The Cusp construction uses the coord R mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L95-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L95-L101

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
variable (V : HSpace E) (R : Type) [CommRing R] [Algebra F R]
omit [NumberField F]

theorem GlobalTheory.Cusp.coordR_mem_iff [Nontrivial R] {W : Submodule E V.V} {x : V.V} :
    coordR (F := F) V R x ∈ extSub (F := F) V R W ↔ x ∈ W := by sorry

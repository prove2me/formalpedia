-- Prove2me | Theorems.hex_54.hex_cc.Thm_GlobalTheory_PlaceComp_mem_lamHat_iff
-- name    : GlobalTheory.PlaceComp.mem_lamHat_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:11:04.909814+00:00
-- url     : https://prove2.me/theorems/54cc3f48-c074-5fb1-aaed-34a313194aa6
-- title:
--   Place Comp: mem lam Hat iff
-- statement:
--   The Place Comp construction uses the mem lam Hat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsIdemOfAlgebraMap.lean#L126-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsIdemOfAlgebraMap.lean#L126-L128

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_8c.hex_de.Def_Formalism_SatakeDualWeyl_StatementG
import Definitions.hex_5d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalConjugationSelfDualLatticesHost
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAdelicUnitaryOfLocalFamilyAlmostAllTrivial
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.PlaceComp
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F}
variable {E}
variable [StarRing E] (hc : CMData F E) (V : HSpace E)

theorem GlobalTheory.PlaceComp.mem_lamHat_iff (y : Fin V.rank → Af F ⊗[F] E) :
    y ∈ lamHat F V ↔ ∀ v, (fun i => evF E v (y i)) ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.latLoc (F := F) V v := by sorry

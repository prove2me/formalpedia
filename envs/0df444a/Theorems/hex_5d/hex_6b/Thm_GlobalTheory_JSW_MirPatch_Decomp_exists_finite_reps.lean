-- Prove2me | Theorems.hex_5d.hex_6b.Thm_GlobalTheory_JSW_MirPatch_Decomp_exists_finite_reps
-- name    : GlobalTheory.JSW.MirPatch.Decomp.exists_finite_reps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:53.938808+00:00
-- url     : https://prove2.me/theorems/5d6bda8c-c749-5a56-a294-7f495d213d2d
-- title:
--   Decomp: exists finite reps
-- statement:
--   The Decomp construction uses the exists finite reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MirabolicCellFiniteUnionLocalDoubleCosets.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MirabolicCellFiniteUnionLocalDoubleCosets.lean#L31-L47

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_82.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemCell
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_70.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MirabolicCellFiniteUnionLocalDoubleCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirPatch GlobalTheory.JSW.MirPatch.Decomp
open GlobalTheory.JSW GlobalTheory.SmGL Topology

theorem GlobalTheory.JSW.MirPatch.Decomp.exists_finite_reps {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K A : Set G} (hK : IsCompact K) (hA : A ⊆ K) (V : Subgroup G) (hV : IsOpen (V : Set G)) :
    ∃ (ι : Type) (_ : Finite ι) (k : ι → G), (∀ i, k i ∈ A) ∧ ∀ a ∈ A, ∃ i, (k i)⁻¹ * a ∈ V := by sorry

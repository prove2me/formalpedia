-- Prove2me | Theorems.hex_4a.hex_14.Thm_P2M_GlobalTheory_T_exists_complexification_of_definiteGroupForms__92683aa9a590
-- name    : P2M_GlobalTheory_T_exists_complexification_of_definiteGroupForms__92683aa9a590
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:51:28.147529+00:00
-- url     : https://prove2.me/theorems/4a149302-d764-513c-9a71-d807f94fad73
-- title:
--   P2 M Global Theory T exists complexification of definite Group Forms  92683aa9a590: P2 M Global Theory T exists complexification of definite Group Forms  92683aa9a590
-- statement:
--   The P2 M Global Theory T exists complexification of definite Group Forms  92683aa9a590 construction uses the P2 M Global Theory T exists complexification of definite Group Forms  92683aa9a590 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsComplexificationOfDefiniteGroupFormsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsComplexificationOfDefiniteGroupFormsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_01.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexificationOfDefiniteGroupForms
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_ae.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexificationOfDefiniteGroupFormsStatement
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_complexification_of_definiteGroupForms__92683aa9a590 : ∀ (K O : Type) [Field K] [NumberField K] [StarRing K] [CommRing O] (o : O →+* K) (σ : K →+* ℂ) (G : Type) [Group G] [Fintype G] (m : Mat1 K G) (e : MonoidAlgebra K G), (∀ x, σ (star x) = starRingEnd ℂ (σ x)) → (∀ y, IsIntegral ℤ (o y)) → m.Laws σ e → ∃ s : Sp1 O (σ.comp o) G, Nonempty (Tie1 σ m s) := by sorry

alias «GlobalTheory».«T».«exists_complexification_of_definiteGroupForms'» := P2M_GlobalTheory_T_exists_complexification_of_definiteGroupForms__92683aa9a590

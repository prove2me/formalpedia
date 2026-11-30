-- Prove2me | Theorems.hex_9f.hex_fd.Thm_P2M_GlobalTheory_T_exists_injective_roots_of_ncard_rootSet__e75328f6e667
-- name    : P2M_GlobalTheory_T_exists_injective_roots_of_ncard_rootSet__e75328f6e667
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:14.304959+00:00
-- url     : https://prove2.me/theorems/9ffd6519-c7dc-5fa9-9d11-4c8cd48b57c6
-- title:
--   P2 M Global Theory T exists injective roots of ncard root Set  e75328f6e667: P2 M Global Theory T exists injective roots of ncard root Set  e75328f6e667
-- statement:
--   The P2 M Global Theory T exists injective roots of ncard root Set  e75328f6e667 construction uses the P2 M Global Theory T exists injective roots of ncard root Set  e75328f6e667 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInjectiveRootsOfNcardRootSetStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInjectiveRootsOfNcardRootSetStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInjectiveRootsOfNcardRootSet
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_57.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInjectiveRootsOfNcardRootSetStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_injective_roots_of_ncard_rootSet__e75328f6e667 : ∀ {A O : Type} [CommRing A] [IsDomain A] [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Algebra A O] (t : ℕ) (P : Polynomial A) (α : Fin t → FractionRing O), Function.Injective (algebraMap A O) → ((P.map (toFr A)).rootSet (AlgebraicClosure (FractionRing A))).ncard = t → P.map ((toFr O).comp (algebraMap A O)) = ∏ c, (Polynomial.X - Polynomial.C (α c)) → ∃ β : Fin t → O, Function.Injective β ∧ P.map (algebraMap A O) = ∏ c, (Polynomial.X - Polynomial.C (β c)) := by sorry

alias «GlobalTheory».«T».«exists_injective_roots_of_ncard_rootSet'» := P2M_GlobalTheory_T_exists_injective_roots_of_ncard_rootSet__e75328f6e667

-- Prove2me | Theorems.hex_ce.hex_a8.Thm_P2M_Formalism_IndefR_Fin_exists_nsmul_mem_cpt__c5cfb3725cb8
-- name    : P2M_Formalism_IndefR_Fin_exists_nsmul_mem_cpt__c5cfb3725cb8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:54:10.664286+00:00
-- url     : https://prove2.me/theorems/cea897e5-6666-5c3a-b65c-0e5ea658b591
-- title:
--   P2 M Formalism Indef R Fin exists nsmul mem cpt  c5cfb3725cb8: P2 M Formalism Indef R Fin exists nsmul mem cpt  c5cfb3725cb8
-- statement:
--   The P2 M Formalism Indef R Fin exists nsmul mem cpt  c5cfb3725cb8 construction uses the P2 M Formalism Indef R Fin exists nsmul mem cpt  c5cfb3725cb8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LatLevel.lean#L17-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LatLevel.lean#L17-L58

import Definitions.hex_8d.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InvForm
import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_4f.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_IndefR_Fin_exists_nsmul_mem_cpt__c5cfb3725cb8 {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    (K : Set X) (hK : IsCompact K) (hKs : ∀ y ∈ K, ∀ n : ℕ, n • y ∈ K) (H : AddSubgroup X)
    (hH : IsOpen (H : Set X)) : ∃ m : ℕ, 0 < m ∧ ∀ y ∈ K, m • y ∈ H := by sorry

alias «Formalism».«IndefR».«Fin».«exists_nsmul_mem_cpt'» := P2M_Formalism_IndefR_Fin_exists_nsmul_mem_cpt__c5cfb3725cb8

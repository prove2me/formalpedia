-- Prove2me | Theorems.hex_92.hex_38.Thm_P2M_GlobalTheory_EtC_GmStep_KillColim_cocone___apply_22877d70e806
-- name    : P2M_GlobalTheory_EtC_GmStep_KillColim_cocone___apply_22877d70e806
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:55:49.971484+00:00
-- url     : https://prove2.me/theorems/9238742e-0607-5fdb-a55a-a215a7d8228d
-- title:
--   P2 M Global Theory Et C Gm Step Kill Colim cocone   apply 22877d70e806: P2 M Global Theory Et C Gm Step Kill Colim cocone   apply 22877d70e806
-- statement:
--   The P2 M Global Theory Et C Gm Step Kill Colim cocone   apply 22877d70e806 construction uses the P2 M Global Theory Et C Gm Step Kill Colim cocone   apply 22877d70e806 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentClassVanishesFinitelyGeneratedSubalgebra.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentClassVanishesFinitelyGeneratedSubalgebra.lean#L65-L66

import Mathlib
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Definitions.hex_e9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralStrictHenselianAcyclicFinitary
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentClassVanishesFinitelyGeneratedSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep GlobalTheory.EtC.GmStep.KillColim
variable (A S : Type) [CommRing A] [CommRing S] [Algebra A S]

theorem P2M_GlobalTheory_EtC_GmStep_KillColim_cocone___apply_22877d70e806 (t : Finset S) (p) :
    ((cocone A S).ι.app t).hom p = laurentMap (Algebra.adjoin A (t : Set S)).val.toRingHom p := by sorry

alias «GlobalTheory».«EtC».«GmStep».«KillColim».«cocone_ι_apply» := P2M_GlobalTheory_EtC_GmStep_KillColim_cocone___apply_22877d70e806

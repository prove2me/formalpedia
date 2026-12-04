-- Prove2me | Theorems.hex_97.hex_b0.Thm_P2M_GlobalTheory_EtC_SpecMapPullbackFunctoriality_spMap_comp__d74a59139abc
-- name    : P2M_GlobalTheory_EtC_SpecMapPullbackFunctoriality_spMap_comp__d74a59139abc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:14:24.531344+00:00
-- url     : https://prove2.me/theorems/97b021db-e73d-54ee-a162-9536cedf1589
-- title:
--   P2 M Global Theory Et C Spec Map Pullback Functoriality sp Map comp  d74a59139abc: P2 M Global Theory Et C Spec Map Pullback Functoriality sp Map comp  d74a59139abc
-- statement:
--   The P2 M Global Theory Et C Spec Map Pullback Functoriality sp Map comp  d74a59139abc construction uses the P2 M Global Theory Et C Spec Map Pullback Functoriality sp Map comp  d74a59139abc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCPullbackBijectiveFiniteStrictlyHenselian.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCPullbackBijectiveFiniteStrictlyHenselian.lean#L16-L18

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_e9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HZeroPullbackTwistBijective
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_a9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroStrictlyHenselianEquiv
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInductionStatement
import Definitions.hex_07.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomotopyInvariantTwistsOfRingEquiv
import Definitions.hex_55.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebra
import Definitions.hex_1d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCPullbackBijectiveFiniteStrictlyHenselian
import Theorems.hex_2b.hex_58.Thm_P2M_GlobalTheory_EtC_HInvIso_spMap_comp__498ab4d67335

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SpecMapPullbackFunctoriality

theorem P2M_GlobalTheory_EtC_SpecMapPullbackFunctoriality_spMap_comp__d74a59139abc {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spMap (g.comp f) = spMap g ≫ spMap f := by sorry

alias «GlobalTheory».«EtC».«SpecMapPullbackFunctoriality».«spMap_comp'» := P2M_GlobalTheory_EtC_SpecMapPullbackFunctoriality_spMap_comp__d74a59139abc

-- Prove2me | Theorems.hex_86.hex_5d.Thm_GlobalTheory_CoreExact_KsC_eq
-- name    : GlobalTheory.CoreExact.KsC_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:16:51.807538+00:00
-- url     : https://prove2.me/theorems/865dd44c-f861-5c9b-ac93-21a45ac2942c
-- title:
--   Core Exact: Ks C eq
-- statement:
--   The Core Exact construction uses the Ks C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIndexBoundCoreOverExactSmallField.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIndexBoundCoreOverExactSmallField.lean#L35-L37

import Mathlib
import Definitions.hex_d3.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldTies
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LargeFor
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCoreJOfChiOKNoVol
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLawsAtStages
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetOfKer
import Definitions.hex_17.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFOAssembledIff
import Definitions.hex_de.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianCodeWordStagesRingOfIntegersFull
import Definitions.hex_6e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianCodeWordStagesHasRootOfUnity
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_c5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApprox
import Definitions.hex_b7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterFiniteIdeleValueMemField
import Definitions.hex_8e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIndexBoundCoreOverExactSmallField
import Theorems.hex_5c.hex_0e.Thm_GlobalTheory_Mem_Top_Enl_KsC_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Theta GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.AtMember
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoreExact

theorem GlobalTheory.CoreExact.KsC_eq (X : Stages) : X.B.KsC = FO X.toD7 := by sorry

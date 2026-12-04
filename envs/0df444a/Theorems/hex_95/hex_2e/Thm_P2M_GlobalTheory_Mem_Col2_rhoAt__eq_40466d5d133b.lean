-- Prove2me | Theorems.hex_95.hex_2e.Thm_P2M_GlobalTheory_Mem_Col2_rhoAt__eq_40466d5d133b
-- name    : P2M_GlobalTheory_Mem_Col2_rhoAt__eq_40466d5d133b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:34:12.767009+00:00
-- url     : https://prove2.me/theorems/952e6b9a-a753-501e-8d2b-0511a289d0e6
-- title:
--   P2 M Global Theory Mem Col2 rho At  eq 40466d5d133b: P2 M Global Theory Mem Col2 rho At  eq 40466d5d133b
-- statement:
--   The P2 M Global Theory Mem Col2 rho At  eq 40466d5d133b construction uses the P2 M Global Theory Mem Col2 rho At  eq 40466d5d133b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ReferenceCharactersFactorTame.lean#L597-L599
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ReferenceCharactersFactorTame.lean#L597-L599

import Mathlib
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_de.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDeterminantKernelOpenAndFactor
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF OverP)
open Formalism.HermitianLatticesTheory (localization₂ gmap)
open GlobalTheory.CharValCompare (IsFr)
open GlobalTheory.TopStep (IsLiftFr)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Ranks} (H : Formalism.BasicNotions.Host R) (SQ : Finset (HeightOneSpectrum (𝓞 H.E))) {n : ℕ}
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 H.E))}
variable {H} {e : Fin R.m → R.Psi → ℚ} (C : HFrame H e)

theorem P2M_GlobalTheory_Mem_Col2_rhoAt__eq_40466d5d133b (ξ : HChar H.E) (i : ℕ) (p : DecoF H.E n ST SG Q) : rhoAt' SQ C ξ i p =
    (muTilQ H SQ C.mu0 (i + 1) * tildeQ H SQ ξ * tildeQ H SQ C.chiPsi ^ ((R.N i / 2 : ℕ) : ℤ)) (detPt H SQ p) := by sorry

alias «GlobalTheory».«Mem».«Col2».«rhoAt'_eq» := P2M_GlobalTheory_Mem_Col2_rhoAt__eq_40466d5d133b

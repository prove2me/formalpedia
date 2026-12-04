-- Prove2me | Theorems.hex_c5.hex_2c.Thm_GlobalTheory_HolDict_ShortVec_archM_of_mem
-- name    : GlobalTheory.HolDict.ShortVec.archM_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:53:05.200059+00:00
-- url     : https://prove2.me/theorems/c52c5f64-66a3-5099-a334-8f0cd19f1410
-- title:
--   Short Vec: arch M of mem
-- statement:
--   The Short Vec construction uses the arch M of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientHeightLowerBoundShortIsotropicVector.lean#L226-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientHeightLowerBoundShortIsotropicVector.lean#L226-L228

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.ShortVec
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}

theorem GlobalTheory.HolDict.ShortVec.archM_of_mem (θ : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) {a : GA D V} (ha : a ∈ GfC V) :
    archM V θ a = 1 := by sorry

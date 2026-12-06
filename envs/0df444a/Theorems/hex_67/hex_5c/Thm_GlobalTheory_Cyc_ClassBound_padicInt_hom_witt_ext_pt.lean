-- Prove2me | Theorems.hex_67.hex_5c.Thm_GlobalTheory_Cyc_ClassBound_padicInt_hom_witt_ext_pt
-- name    : GlobalTheory.Cyc.ClassBound.padicInt_hom_witt_ext_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:19.106112+00:00
-- url     : https://prove2.me/theorems/675c35d1-2e78-52b8-b270-b1231e3d6d67
-- title:
--   Class Bound: padic Int hom witt ext pt
-- statement:
--   The Class Bound construction uses the padic Int hom witt ext pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineExtensionClassBound.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineExtensionClassBound.lean#L31-L43

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionBoundOfWeightHypStatement
import Definitions.hex_a9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesLatticeTrivialQuotientStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisOfSubmodule
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Cocycle
import Definitions.hex_c5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCocTmulOne
import Definitions.hex_92.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContractEquivariant
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExpStarZeroNear
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryBcrisOfDualExponentialZeroStatement
import Definitions.hex_3b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulMemHfDOfRestriction
import Definitions.hex_9a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLayerIff
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_63.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionClassBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.ClassBound
open TensorProduct
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Cyc.ClassBound.padicInt_hom_witt_ext_pt {R : Type} [CommRing R] [CharP R l]
    (f g : ℤ_[l] →+* WittVector l R) (z : ℤ_[l]) : f z = g z := by sorry

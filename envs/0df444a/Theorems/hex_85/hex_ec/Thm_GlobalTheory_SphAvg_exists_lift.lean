-- Prove2me | Theorems.hex_85.hex_ec.Thm_GlobalTheory_SphAvg_exists_lift
-- name    : GlobalTheory.SphAvg.exists_lift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:58:37.991433+00:00
-- url     : https://prove2.me/theorems/85ec88ee-ce0d-50bf-993b-0ecca77d1140
-- title:
--   Sph Avg: exists lift
-- statement:
--   The Sph Avg construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceFixedVectorSumSphericalImages.lean#L17-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceFixedVectorSumSphericalImages.lean#L17-L38

import Mathlib
import Definitions.hex_82.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSplit
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_67.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsParahoricTypeVectorAtConjugatePlace
import Definitions.hex_d4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceFixedVectorSumSphericalImages
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_8b.hex_26.Thm_GlobalTheory_InertUmax_exists_lift
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.SphAvg
open GlobalTheory.SplitWeil
variable {L : Type} [Field L] [NumberField L] [IsCMField L]

theorem GlobalTheory.SphAvg.exists_lift {n : ℕ} (s : SplitPlace L)
    (i : s.v.adicCompletion (maximalRealSubfield L) ≃+* s.w.adicCompletion L) (hi : Continuous i)
    (y : GL (Fin n) (s.w.adicCompletion L)) (hy : y ∈ KO (s.w.adicCompletion L) (Fin n)) :
    ∃ κ : GAf L n, κ ∈ Umax L n ∧ TrivOutside {s.v} κ ∧
      Matrix.GeneralLinearGroup.map i.toRingHom (s.loc n κ) = y := by sorry

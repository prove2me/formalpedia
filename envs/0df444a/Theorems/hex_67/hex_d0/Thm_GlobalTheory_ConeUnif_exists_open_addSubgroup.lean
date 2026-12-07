-- Prove2me | Theorems.hex_67.hex_d0.Thm_GlobalTheory_ConeUnif_exists_open_addSubgroup
-- name    : GlobalTheory.ConeUnif.exists_open_addSubgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:15:11.135149+00:00
-- url     : https://prove2.me/theorems/67d04806-cd94-5326-a162-c6c24fb78730
-- title:
--   Cone Unif: exists open add Subgroup
-- statement:
--   The Cone Unif construction uses the exists open add Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactUnitarySchrodingerInvariance.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactUnitarySchrodingerInvariance.lean#L20-L34

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartz
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizer
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
import Definitions.hex_43.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactUnitarySchrodingerInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeUnif

theorem GlobalTheory.ConeUnif.exists_open_addSubgroup (F : Type) [Field F] [NumberField F] {I : Type} [Fintype I]
    (V : Set (I → FiniteAdeleRing (𝓞 F) F)) (hV : V ∈ 𝓝 (0 : I → FiniteAdeleRing (𝓞 F) F)) :
    ∃ U : AddSubgroup (I → FiniteAdeleRing (𝓞 F) F), IsOpen (U : Set (I → FiniteAdeleRing (𝓞 F) F)) ∧
      ∀ η ∈ U, η ∈ V := by sorry

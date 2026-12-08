-- Prove2me | Theorems.hex_5f.hex_7c.Thm_GlobalTheory_ArchEigen_schrF_comm
-- name    : GlobalTheory.ArchEigen.schrF_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T00:24:08.457484+00:00
-- url     : https://prove2.me/theorems/5f7c85c5-70c8-5126-82c9-2140a2ba29cb
-- title:
--   Arch Eigen: schr F comm
-- statement:
--   The Arch Eigen construction uses the schr F comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeATripleFourth.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeATripleFourth.lean#L22-L33

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_58.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsInf
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeminormWeylAlg
import Definitions.hex_04.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartFoldStatement
import Definitions.hex_15.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairPeriodIdentityCaseA
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATwoTriplesIdentityFirstStatement
import Definitions.hex_02.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATwoTriplesIdentitySecondStatement
import Definitions.hex_ea.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeATripleFourth
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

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
open Classical
open GlobalTheory GlobalTheory.ArchEigen

theorem GlobalTheory.ArchEigen.schrF_comm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : V → V → ℝ}
    (hP : GlobalTheory.ArchUniq.IsPairing P) (w w' : V × V) (f : V → ℂ) (z : V) :
    GlobalTheory.ArchUniq.schrF P w (GlobalTheory.ArchUniq.schrF P w' f) z =
      Complex.exp (-(2 * Real.pi * Complex.I) * ((GlobalTheory.ArchUniq.omega P w w' : ℝ) : ℂ)) *
        GlobalTheory.ArchUniq.schrF P w' (GlobalTheory.ArchUniq.schrF P w f) z := by sorry

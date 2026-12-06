-- Prove2me | Theorems.hex_99.hex_09.Thm_GlobalTheory_HoweD_cplxD_apply
-- name    : GlobalTheory.HoweD.cplxD_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:24:27.960805+00:00
-- url     : https://prove2.me/theorems/9909af51-eaf7-5fc7-a114-271373227ea5
-- title:
--   Howe D: cplx D apply
-- statement:
--   The Howe D construction uses the cplx D apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaussianVacuumFramesPlaceSignatures.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaussianVacuumFramesPlaceSignatures.lean#L23-L24

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockVacuumGaussianFrames
import Definitions.hex_d5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTraceSymplecticOrthonormalFramesStatement
import Definitions.hex_7b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussianVacuumFramesPlaceSignatures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.HoweD GlobalTheory.FockVacuum
noncomputable section
open GlobalTheory GlobalTheory.HoweD
variable {ι : Type} {P Q R S : ι → ℕ}

theorem GlobalTheory.HoweD.cplxD_apply (c : ∀ w : ι, Matrix (Ix (P w) (Q w)) (Ix (R w) (S w)) ℂ) (w : ι) (a : Ix (P w) (Q w)) (b : Ix (R w) (S w)) :
    cplxD ι P Q R S c w a b = lineSign a b * Complex.I * c w a b := by sorry

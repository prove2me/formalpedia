-- Prove2me | Theorems.hex_4e.hex_c2.Thm_GlobalTheory_AdelMatLatRight_transpose_mem_latAtV
-- name    : GlobalTheory.AdelMatLatRight.transpose_mem_latAtV
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:05:27.459839+00:00
-- url     : https://prove2.me/theorems/4ec2a3bc-f091-5eb8-a1f5-6c749544b499
-- title:
--   Adel Mat Lat Right: transpose mem lat At V
-- statement:
--   The Adel Mat Lat Right construction uses the transpose mem lat At V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeStableAlmostAllPlacesRight.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeStableAlmostAllPlacesRight.lean#L15-L32

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_e6.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesLeft
import Definitions.hex_d2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesRight
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.AdelMatLatRight
open NumberField IsDedekindDomain
open Matrix

theorem GlobalTheory.AdelMatLatRight.transpose_mem_latAtV {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {n d : ℕ}
    (X : _root_.GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n) (Y : _root_.GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E d)
    (w : _root_.GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) :
    ∀ γ ∈ _root_.GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.latAtV X Y w, γᵀ ∈ _root_.GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.latAtV Y X w := by sorry

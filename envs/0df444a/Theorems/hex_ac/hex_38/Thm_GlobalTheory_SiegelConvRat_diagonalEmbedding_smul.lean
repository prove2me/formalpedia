-- Prove2me | Theorems.hex_ac.hex_38.Thm_GlobalTheory_SiegelConvRat_diagonalEmbedding_smul
-- name    : GlobalTheory.SiegelConvRat.diagonalEmbedding_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:00:10.06846+00:00
-- url     : https://prove2.me/theorems/ac380d74-1ecc-598f-937c-63d9f2b72ea3
-- title:
--   Siegel Conv Rat: diagonal Embedding smul
-- statement:
--   The Siegel Conv Rat construction uses the diagonal Embedding smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxModelCoordinates.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxModelCoordinates.lean#L21-L23

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
import Definitions.hex_be.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxModelCoordinates
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
noncomputable section
open GlobalTheory GlobalTheory.SiegelConvRat
open GlobalTheory.SiegelConv

theorem GlobalTheory.SiegelConvRat.diagonalEmbedding_smul {F : Type} [Field F] [NumberField F] {κ : Type} (c : F) (p : (κ → F) × (κ → F)) :
    ratP (c • p) = algebraMap F (AF F) c • ratP p := by sorry

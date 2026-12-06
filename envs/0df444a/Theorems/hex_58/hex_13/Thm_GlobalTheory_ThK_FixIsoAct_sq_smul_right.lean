-- Prove2me | Theorems.hex_58.hex_13.Thm_GlobalTheory_ThK_FixIsoAct_sq_smul_right
-- name    : GlobalTheory.ThK.FixIsoAct.sq_smul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:19:23.892554+00:00
-- url     : https://prove2.me/theorems/5813bdf3-9559-5b90-804b-722dc3919d2d
-- title:
--   Fix Iso Act: sq smul right
-- statement:
--   The Fix Iso Act construction uses the sq smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneEisensteinConstantTerm.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneEisensteinConstantTerm.lean#L40-L44

import Mathlib
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_27.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneEisensteinConstantTerm
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_19.hex_c8.Thm_GlobalTheory_ThetaLine_sq_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open Matrix
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FixIsoAct
variable {A : Type} [CommRing A] (c : A →+* A)

theorem GlobalTheory.ThK.FixIsoAct.sq_smul_right {n : ℕ} (J : Matrix (Fin n) (Fin n) A) (a : A) (p q : Fin n → A) :
    sq c J p (a • q) = c a * sq c J p q := by sorry

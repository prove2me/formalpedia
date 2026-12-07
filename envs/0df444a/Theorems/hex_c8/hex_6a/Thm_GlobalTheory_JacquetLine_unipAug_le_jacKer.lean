-- Prove2me | Theorems.hex_c8.hex_6a.Thm_GlobalTheory_JacquetLine_unipAug_le_jacKer
-- name    : GlobalTheory.JacquetLine.unipAug_le_jacKer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:10:22.059568+00:00
-- url     : https://prove2.me/theorems/c86a559b-282c-5ca6-a46c-125beb4717f4
-- title:
--   Jacquet Line: unip Aug le jac Ker
-- statement:
--   The Jacquet Line construction uses the unip Aug le jac Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipAugLeJacKer.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipAugLeJacKer.lean#L25-L26

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JacquetLine
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d d₁ : ℕ} {X : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.JacquetLine.unipAug_le_jacKer (om : Rep σ X W) (H' : Plane E d d₁) (v : Pl F) : unipAug om H' v ≤ jacKer om H' v := by sorry

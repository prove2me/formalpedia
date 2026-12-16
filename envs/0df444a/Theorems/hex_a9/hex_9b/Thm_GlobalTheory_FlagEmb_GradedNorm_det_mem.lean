-- Prove2me | Theorems.hex_a9.hex_9b.Thm_GlobalTheory_FlagEmb_GradedNorm_det_mem
-- name    : GlobalTheory.FlagEmb.GradedNorm.det_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:07:38.942487+00:00
-- url     : https://prove2.me/theorems/a99b9404-cc72-589c-aa0c-812137f75534
-- title:
--   Graded Norm: det mem
-- statement:
--   The Graded Norm construction uses the det mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SInfMulNormPlk.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SInfMulNormPlk.lean#L13-L17

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralPivotDecomposition
import Definitions.hex_5c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SInfMulNormPlk
import Theorems.hex_02.hex_b2.Thm_GlobalTheory_CombMinor_det_mem
import Theorems.hex_63.hex_cc.Thm_GlobalTheory_FrameCmp_TraitCmp_det_mem
import Theorems.hex_47.hex_5e.Thm_GlobalTheory_HolEval_det_mem
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_13.hex_5f.Thm_GlobalTheory_OneBasis_Places_det_mem
import Theorems.hex_95.hex_f1.Thm_GlobalTheory_SS_Ord_det_mem
import Theorems.hex_60.hex_43.Thm_GlobalTheory_ZH_MinorBundle_det_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.GradedNorm
open Matrix

theorem GlobalTheory.FlagEmb.GradedNorm.det_mem {C : Type} [Field C] (W : ValuationSubring C) {k : ℕ} (A : Matrix (Fin k) (Fin k) C)
    (h : ∀ i j, A i j ∈ W) : A.det ∈ W := by sorry

-- Prove2me | Theorems.hex_bb.hex_83.Thm_GlobalTheory_BottomWt_prX_Cgrp_KO_one
-- name    : GlobalTheory.BottomWt.prX_Cgrp_KO_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T02:55:19.106826+00:00
-- url     : https://prove2.me/theorems/bb838c34-3385-59a7-a7f2-6fd265b54941
-- title:
--   Bottom Wt: pr X Cgrp KO one
-- statement:
--   The Bottom Wt construction uses the pr X Cgrp KO one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BottomSphericalCardWeightIndex.lean#L47-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BottomSphericalCardWeightIndex.lean#L47-L67

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsOpenKerUnramMulTame
import Definitions.hex_31.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdNBlockTriangular
import Definitions.hex_67.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BottomSphericalCardWeightIndex
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl GlobalTheory.QTw ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BottomWt
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.BottomWt.prX_Cgrp_KO_one (n : Type) [Fintype n] [DecidableEq n] (c : ℕ) :
    prX (Cgrp (KO k (n ⊕ Fin c)) 1) = KO k n := by sorry

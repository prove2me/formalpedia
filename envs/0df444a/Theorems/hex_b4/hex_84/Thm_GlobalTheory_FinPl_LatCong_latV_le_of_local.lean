-- Prove2me | Theorems.hex_b4.hex_84.Thm_GlobalTheory_FinPl_LatCong_latV_le_of_local
-- name    : GlobalTheory.FinPl.LatCong.latV_le_of_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T15:32:18.774722+00:00
-- url     : https://prove2.me/theorems/b484d3c9-da0c-5552-a929-56da9662fe6b
-- title:
--   Lat Cong: lat V le of local
-- statement:
--   The Lat Cong construction uses the lat V le of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HomLatticeAtPlacesCongrLocalLattices.lean#L89-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HomLatticeAtPlacesCongrLocalLattices.lean#L89-L173

import Mathlib
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_d1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorOneApply
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneSubIdemQMulSelf
import Definitions.hex_2a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticesAgreeAlmostEverywhere
import Definitions.hex_4f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeAtPlacesCongrLocalLattices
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LocMod GlobalTheory.SplitWeil ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LatCong
open GlobalTheory.FinPl.SetCut
variable {D : D7}
set_option maxHeartbeats 2000000

theorem GlobalTheory.FinPl.LatCong.latV_le_of_local (S : HSp D) (N M : Lat S) (hN : Submodule.IsLattice D.host.E N)
    (hM : Submodule.IsLattice D.host.E M) (P : Pl D → Prop)
    (h : ∀ p, P p → latV S N (· = p) ≤ latV S M (· = p)) : latV S N P ≤ latV S M P := by sorry

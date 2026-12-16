-- Prove2me | Theorems.hex_69.hex_21.Thm_GlobalTheory_Mem_R3_SelC_nuT_eq
-- name    : GlobalTheory.Mem.R3.SelC.nuT_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:55:39.436771+00:00
-- url     : https://prove2.me/theorems/6921e7cc-3327-515f-bf81-6a38acc8899d
-- title:
--   Sel C: nu T eq
-- statement:
--   The Sel C construction uses the nu T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSelfDualLatticeNormOneIdealRankOne.lean#L169-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSelfDualLatticeNormOneIdealRankOne.lean#L169-L180

import Mathlib
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColRecCEvBijective
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NuRowSuccEqWt
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Definitions.hex_c8.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubDetSubStdL
import Definitions.hex_42.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90USurjective
import Definitions.hex_46.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSelfDualLatticeNormOneIdealRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.L2.Indef GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.R3
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.SelC
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l))

theorem GlobalTheory.Mem.R3.SelC.nuT_eq (u : B.Word) {i : ℕ} (hi : i < B.R.m) (τ : Tau B.R) (r : Fin (B.R.N i)) :
    ((nuT (I.rec7 l Z) u i τ r : ℕ) : ℤ) = (B.wts.nuW u (i + 1) τ).w r := by sorry

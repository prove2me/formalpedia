-- Prove2me | Theorems.hex_97.hex_2a.Thm_GlobalTheory_Mem_Col2_IndEq_Wx_pull
-- name    : GlobalTheory.Mem.Col2.IndEq.Wx_pull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:48:57.501592+00:00
-- url     : https://prove2.me/theorems/972a0eb1-71e8-5208-9e56-eea597278320
-- title:
--   Ind Eq: Wx pull
-- statement:
--   The Ind Eq construction uses the Wx pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GmapToAddSubgroup.lean#L129-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GmapToAddSubgroup.lean#L129-L132

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Definitions.hex_a1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRational
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT GlobalTheory.Mem.Col2.JetEx GlobalTheory.MomT.ThShape
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IndEq
variable {X : Fields} (A : Amb X) {a b : ℕ}

theorem GlobalTheory.Mem.Col2.IndEq.Wx_pull (hX : X.Ok) (γ : UF X.E a) (γ' : UF X.E b) (x : HomE X.E a b) (F : VCx X.Tau a b → ℂ) (z : VCx X.Tau a b) :
    Wx A (conjH γ.1 γ'.1 x) (fun v => F (A.pullV a b γ.1 γ'.1 v)) z = Wx A x F (A.pullV a b γ.1 γ'.1 z) := by sorry

-- Prove2me | Theorems.hex_cf.hex_d5.Thm_GlobalTheory_KerDia_Eqv_th_move
-- name    : GlobalTheory.KerDia.Eqv.th_move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:32:09.820471+00:00
-- url     : https://prove2.me/theorems/cfd52dd3-d294-53db-b8b1-bc0c48c171ae
-- title:
--   Eqv: th move
-- statement:
--   The Eqv construction uses the th move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PolOfFnOfOne.lean#L476-L521
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PolOfFnOfOne.lean#L476-L521

import Mathlib
import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaStepDistributionEquivariantRational
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_b9.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPOf
import Definitions.hex_79.hex_f5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPStepCIff
import Definitions.hex_22.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_ENatEq
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Definitions.hex_72.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkVolLaHyp
import Definitions.hex_e4.hex_b6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkConj
import Definitions.hex_3c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PolOfFnOfOne
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerDia GlobalTheory.KerDia.Eqv
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.KerDia
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (h : I.Ok) (u : B.Word) (a : I.ι) (i : ℕ)
  {b : (I.stp u a i).β} {b' : (I.stp u a (i + 1)).β} (q : (I.stp u a i).D b) (q' : (I.stp u a (i + 1)).D b')
include h
set_option maxHeartbeats 1000000

theorem GlobalTheory.KerDia.Eqv.th_move (g : (I.stp u a i).G b) (g' : (I.stp u a (i + 1)).G b') (z : VCx B.fields.Tau (B.R.N i) (B.R.N (i + 1))) :
    I.rho u a i b ((I.stp u a i).act b g q) * I.rho' u a i b' ((I.stp u a (i + 1)).act b' g' q') *
        I.th u a i b b' ((I.stp u a i).act b g q) ((I.stp u a (i + 1)).act b' g' q') z =
      (detPow B.fields.emb B.embLL ((I.stp u a i).gam b g) ((I.chain l u a).sSharp i))⁻¹ *
        detPow B.fields.emb B.embLL ((I.stp u a (i + 1)).gam b' g') ((I.chain l u a).sDiv i) *
        B.embLL (((I.stp u a (i + 1)).chr b' g' * ((I.stp u a i).chr b g)⁻¹ : B.fields.Kˣ) : B.fields.K) *
        (I.rho u a i b q * I.rho' u a i b' q') *
        I.th u a i b b' q q' (TE.mulL (matAt B.fields.emb B.embLL ((I.stp u a (i + 1)).gam b' g')⁻¹)
          (matAt B.fields.emb B.embLL ((I.stp u a i).gam b g)) z) := by sorry

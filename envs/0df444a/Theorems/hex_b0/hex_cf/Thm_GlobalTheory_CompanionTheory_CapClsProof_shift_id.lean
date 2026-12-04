-- Prove2me | Theorems.hex_b0.hex_cf.Thm_GlobalTheory_CompanionTheory_CapClsProof_shift_id
-- name    : GlobalTheory.CompanionTheory.CapClsProof.shift_id
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:20:20.458899+00:00
-- url     : https://prove2.me/theorems/b0cfd00b-b86b-5972-a642-75b662bb3cde
-- title:
--   Cap Cls Proof: shift id
-- statement:
--   The Cap Cls Proof construction uses the shift id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondLeviFamily.lean#L267-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondLeviFamily.lean#L267-L274

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_39.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSum
import Definitions.hex_55.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CenterActionCommutesLeviDifference
import Definitions.hex_ed.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteLeviBoundaryAndLift
import Definitions.hex_ca.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarOnWeightSpace
import Definitions.hex_4e.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActionUnipotentRadicalRealStatement
import Definitions.hex_de.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SuccAboveCastSuccCastSucc
import Definitions.hex_d4.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondLeviFamily
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapClsProof
open Formalism.REAL (GlRel qdet qminor)
open CompanionTheory.D.LK (Pos)
open GlobalTheory.CompanionTheory.RgCOBlock (fa fb sz)
open GlobalTheory.SmGL (stdBlocks)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.CapClsProof.shift_id (lam : Fin n → ℤ) (lev : Fin n → ℕ) (hm : Monotone lev) (j : ℕ) :
    (∑ a ∈ blk lev j, ((muQ lam lev a + 2 * rhoU lev a : ℝ) : ℂ)) - ((blk lev j).card : ℂ) * (sg lev j + sg lev j) =
      2 * ∑ a ∈ blk lev j, (Lr lam a : ℂ) := by sorry

-- Prove2me | Theorems.hex_af.hex_ae.Thm_GlobalTheory_CompanionTheory_PairBridge_bdL_apply
-- name    : GlobalTheory.CompanionTheory.PairBridge.bdL_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:03:13.626551+00:00
-- url     : https://prove2.me/theorems/afae854e-eba3-58c2-891b-2c41dfa4a979
-- title:
--   Pair Bridge: bd L apply
-- statement:
--   The Pair Bridge construction uses the bd L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ActionUnipotentRadicalReal.lean#L161-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ActionUnipotentRadicalReal.lean#L161-L176

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_ec.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityGenericUnitaryStatement
import Definitions.hex_8c.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityTopCycleStatement
import Definitions.hex_a9.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActionUnipotentRadicalReal
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairBridge
open CompanionTheory.D.LK (Pos key)
open PositivityTheory.RgBcC.RealD (annL creL liftL xL bdL adLL adCL evLc evLv evKP kA pA inUU omU SuppL DegL IsPairA)
open GlobalTheory.CompanionTheory.PairMult (annq creq liftq Tl Ts bdq adLq lFq c1 c2 ev2 evB SuppQ DegQ inUL inKU omQ topq PairRel IsSubL)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open Classical

theorem GlobalTheory.CompanionTheory.PairBridge.bdL_apply (S : Lr n → Prop) (E1 E2 : Fin n → Fin n → Module.End ℂ V) (x : Finset (Lr n) → V) :
    bdL S E1 E2 x = (∑ l : Lr n, if S l then liftL n (xL E1 E2 l) (annL l x) else 0) +
      ∑ l : Lr n, ∑ m : Lr n, ∑ k : Lr n,
        if S l ∧ S m ∧ l.2.1.2 = m.2.1.1 ∧ k.1 = xor l.1 m.1 ∧ k.2.1.1 = l.2.1.1 ∧ k.2.1.2 = m.2.1.2 then
          creL k (annL m (annL l x)) else 0 := by sorry

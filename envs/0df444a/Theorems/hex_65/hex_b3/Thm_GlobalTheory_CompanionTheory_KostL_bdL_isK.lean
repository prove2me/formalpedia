-- Prove2me | Theorems.hex_65.hex_b3.Thm_GlobalTheory_CompanionTheory_KostL_bdL_isK
-- name    : GlobalTheory.CompanionTheory.KostL.bdL_isK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:10:52.511049+00:00
-- url     : https://prove2.me/theorems/65b3c19a-3913-55cf-8147-4f5710adf77c
-- title:
--   Kost L: bd L is K
-- statement:
--   The Kost L construction uses the bd L is K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VanishingKernelLeviReal.lean#L194-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VanishingKernelLeviReal.lean#L194-L204

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_f7.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermOfMapEq
import Definitions.hex_b2.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanishingKernelLeviReal
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_93.hex_68.Thm_GlobalTheory_TracedComatrix_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KostL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.RealMult.Kost
open CompanionTheory.D.LK (Pos Cn Sup Wt bd lift allT Ft InN ev evK evd Ref key sg ann cre cpt wt om)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open Formalism.REAL (GlRel KHighest IsWeight etr)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.KostL.bdL_isK (E1 E2 : Fin n → Fin n → Module.End ℂ V) :
    bdL isK E1 E2 = (∑ i : Pos n, (liftL n (kA E1 E2 i.1.1 i.1.2) : Module.End ℂ (Cq n V)) * annL ((false, i) : Lt n)) +
      ∑ i : Pos n, ∑ j : Pos n, ∑ k : Pos n,
        if i.1.2 = j.1.1 ∧ k.1.1 = i.1.1 ∧ k.1.2 = j.1.2 then
          creL ((false, k) : Lt n) * annL ((false, j) : Lt n) * annL ((false, i) : Lt n) else 0 := by sorry

-- Prove2me | Theorems.hex_59.hex_86.Thm_Formalism_L2_KerInert_admissible_eleventh_of_facts
-- name    : Formalism.L2.KerInert.admissible_eleventh_of_facts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:22:34.835984+00:00
-- url     : https://prove2.me/theorems/59867ffe-f1f4-56ab-a67a-8454032445a8
-- title:
--   Ker Inert: admissible eleventh of facts
-- statement:
--   The Ker Inert construction uses the admissible eleventh of facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/FinalA.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/FinalA.lean#L29-L33

import Definitions.hex_9a.hex_f2.Def_Formalism_LocalToGlobal_InertKernelTheory_AdmissibleAllLevels
import Definitions.hex_89.hex_97.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeProp
import Definitions.hex_90.hex_3f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeWInertOfSigma
import Definitions.hex_87.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PadicNormTwoHundredSixteenEqOneOfFiveLe
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_ce.hex_1c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleThirdOfSecondEleventh
import Definitions.hex_90.hex_a0.Def_Formalism_LocalToGlobal_InertKernelTheory_FinalA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend

theorem Formalism.L2.KerInert.admissible_eleventh_of_facts (h : FactsA) (D : Formalism.BasicNotions.D7) (cc : Ideal (NumberField.RingOfIntegers D.host.K)) (δ : ℂ) (p : ℕ)
    [Fact p.Prime] (g : G1 p) (hLT : LTIso g) (hAt : At D cc δ g) (h5 : 5 ≤ p) (hin : InertK D p)
    (hW : ModelOverW g.lam g.abelian₂ g.C) (X : Formalism.MainNotions.FormalGroupSystem.Sys p) (Y : Formalism.MainNotions.FormalGroupSystem.Pend X) (hY : Y.be = beLT hLT) :
    Formalism.MainNotions.FormalGroupSystem.adm11 D X Y := by sorry

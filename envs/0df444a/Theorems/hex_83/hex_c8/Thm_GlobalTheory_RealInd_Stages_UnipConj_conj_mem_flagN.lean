-- Prove2me | Theorems.hex_83.hex_c8.Thm_GlobalTheory_RealInd_Stages_UnipConj_conj_mem_flagN
-- name    : GlobalTheory.RealInd.Stages.UnipConj.conj_mem_flagN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:07:24.296585+00:00
-- url     : https://prove2.me/theorems/83c87d14-c77f-5ed0-890a-c3bf1f868ebe
-- title:
--   Unip Conj: conj mem flag N
-- statement:
--   The Unip Conj construction uses the conj mem flag N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviConjugatesUnipotentRefined.lean#L36-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviConjugatesUnipotentRefined.lean#L36-L58

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
import Definitions.hex_13.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviConjugatesUnipotentRefined
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c7.hex_a5.Thm_GlobalTheory_FlagLeviGroup_conj_mem_flagN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
open GlobalTheory.RealInd.Stages Finset GlobalTheory.FlagMeas Formalism.REAL
open GlobalTheory GlobalTheory.RealInd GlobalTheory.RealInd.Stages GlobalTheory.RealInd.Stages.UnipConj
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.RealInd.Stages.UnipConj.conj_mem_flagN {a : ℕ} {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}
    (m : Formalism.REAL.UJ ε) (hm : m ∈ flagM ε W) (u : Formalism.REAL.UJ ε) (hu : u ∈ flagN ε W) :
    m * u * m⁻¹ ∈ flagN ε W := by sorry

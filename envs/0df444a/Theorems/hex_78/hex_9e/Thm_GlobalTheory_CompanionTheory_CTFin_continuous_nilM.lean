-- Prove2me | Theorems.hex_78.hex_9e.Thm_GlobalTheory_CompanionTheory_CTFin_continuous_nilM
-- name    : GlobalTheory.CompanionTheory.CTFin.continuous_nilM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:08:39.188133+00:00
-- url     : https://prove2.me/theorems/789ed436-e1cf-59d5-a313-7741d348d4cd
-- title:
--   CTFin: continuous nil M
-- statement:
--   The CTFin construction uses the continuous nil M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermLeviParabolicFormula.lean#L127-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermLeviParabolicFormula.lean#L127-L132

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspForm
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Definitions.hex_e7.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLeviParabolicFormula
import Theorems.hex_eb.hex_a9.Thm_GlobalTheory_CuspRep_JointCont_continuous_nilM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin
variable {a r : ℕ} {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.CTFin.continuous_nilM {S : Type} [CommRing S] [TopologicalSpace S] :
    Continuous (nilM : (BlockIx a r → S) → Matrix (Fin a) (Fin a) S) := by sorry

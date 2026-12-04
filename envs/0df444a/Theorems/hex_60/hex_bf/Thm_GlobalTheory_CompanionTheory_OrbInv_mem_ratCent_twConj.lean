-- Prove2me | Theorems.hex_60.hex_bf.Thm_GlobalTheory_CompanionTheory_OrbInv_mem_ratCent_twConj
-- name    : GlobalTheory.CompanionTheory.OrbInv.mem_ratCent_twConj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:38:26.486505+00:00
-- url     : https://prove2.me/theorems/60bfe2f6-d197-5805-bde4-03c7b1c55034
-- title:
--   Orb Inv: mem rat Cent tw Conj
-- statement:
--   The Orb Inv construction uses the mem rat Cent tw Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemRatCentTwConj.lean#L27-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemRatCentTwConj.lean#L27-L49

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_d7.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRatCentTwConj
import Theorems.hex_84.hex_2a.Thm_PositivityTheory_Rg_Tf_Loc_mem_twCent
import Theorems.hex_de.hex_af.Thm_PositivityTheory_Rg_Tf_Loc_twConj_mul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (quotIntegral IsQuotNormaliser twConj twConj_mul_left mem_twCent)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbInv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.OrbInv.mem_ratCent_twConj (g d : GL (Fin n) E) (x : GA E n) :
    x ∈ ratCent (twConj (thetaE E n) g d) ↔ ratGL E n g * x * (ratGL E n g)⁻¹ ∈ ratCent d := by sorry

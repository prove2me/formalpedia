-- Prove2me | Theorems.hex_57.hex_bd.Thm_GlobalTheory_MinorJet_hasDerivAt_exp_entry
-- name    : GlobalTheory.MinorJet.hasDerivAt_exp_entry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:54:12.945335+00:00
-- url     : https://prove2.me/theorems/57bde8f7-4fc2-4f99-8b50-6b5fc1362de4
-- title:
--   Minor Jet: has Deriv At exp entry
-- statement:
--   The Minor Jet construction uses the has Deriv At exp entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DerivLeadMinorExpHermitianZeroDiag.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DerivLeadMinorExpHermitianZeroDiag.lean#L12-L20

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_93.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivLeadMinorExpHermitianZeroDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.MinorJet
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.MinorJet.hasDerivAt_exp_entry {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (i j : Fin n) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((u : ℂ) • Y) i j)
      ((NormedSpace.exp ((s : ℂ) • Y) * Y) i j) s := by sorry

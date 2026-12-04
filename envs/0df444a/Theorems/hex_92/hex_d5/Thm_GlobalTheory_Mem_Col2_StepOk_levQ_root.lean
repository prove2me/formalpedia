-- Prove2me | Theorems.hex_92.hex_d5.Thm_GlobalTheory_Mem_Col2_StepOk_levQ_root
-- name    : GlobalTheory.Mem.Col2.StepOk.levQ_root
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:49:15.454485+00:00
-- url     : https://prove2.me/theorems/92d531b5-49ec-58a8-975d-d55139c96276
-- title:
--   Step Ok: lev Q root
-- statement:
--   The Step Ok construction uses the lev Q root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteOrbitsOfFiniteFibres.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteOrbitsOfFiniteFibres.lean#L49-L56

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.StepOk
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}

theorem GlobalTheory.Mem.Col2.StepOk.levQ_root (Θ : LevQFam X.E X.K n Q) (h : ∀ P g, ∃ m : ℕ, 0 < m ∧ (Θ P).lam g ^ m = 1) (g : Θ.grp) :
    ∃ k : ℕ, 0 < k ∧ Θ.chr g ^ k = 1 := by sorry

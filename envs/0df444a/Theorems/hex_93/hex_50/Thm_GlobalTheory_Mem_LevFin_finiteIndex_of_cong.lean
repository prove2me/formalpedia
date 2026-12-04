-- Prove2me | Theorems.hex_93.hex_50.Thm_GlobalTheory_Mem_LevFin_finiteIndex_of_cong
-- name    : GlobalTheory.Mem.LevFin.finiteIndex_of_cong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:10:23.231218+00:00
-- url     : https://prove2.me/theorems/9350ab12-7f35-5338-8069-7f7c5156d222
-- title:
--   Lev Fin: finite Index of cong
-- statement:
--   The Lev Fin construction uses the finite Index of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L41-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L41-L95

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.CongLevel GlobalTheory.GO.ChRoot
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevFin
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
variable [StarRing E]

theorem GlobalTheory.Mem.LevFin.finiteIndex_of_cong {n c : ℕ} (hc : (c : E) ≠ 0) (H : Subgroup (GLint E n P))
    (hH : ∀ κ : GLint E n P, (∀ x ∈ stdAt E n P, (c : E)⁻¹ • (κ.1 x - x) ∈ stdAt E n P) → κ ∈ H) : H.FiniteIndex := by sorry

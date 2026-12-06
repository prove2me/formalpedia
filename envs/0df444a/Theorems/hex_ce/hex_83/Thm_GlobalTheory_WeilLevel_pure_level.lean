-- Prove2me | Theorems.hex_ce.hex_83.Thm_GlobalTheory_WeilLevel_pure_level
-- name    : GlobalTheory.WeilLevel.pure_level
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:26:10.019209+00:00
-- url     : https://prove2.me/theorems/ce835b3c-2e7b-58ee-a64d-0475aaff7661
-- title:
--   Weil Level: pure level
-- statement:
--   The Weil Level construction uses the pure level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFixedBySchroedingerOpenFiniteSubgr.lean#L77-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFixedBySchroedingerOpenFiniteSubgr.lean#L77-L136

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_89.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasisStatement
import Definitions.hex_0e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CtxExists
import Definitions.hex_1c.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFixedBySchroedingerOpenFiniteSubgr
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical Topology
noncomputable section
open GlobalTheory GlobalTheory.WeilLevel
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem GlobalTheory.WeilLevel.pure_level [Invertible (2 : AF F)] (ψ : AddChar (AF F) ℂ) (hF : IsTotallyReal F) (hψ : IsCharAF F ψ)
    (f : SchwartzMap (Fin N → mixedEmbedding.mixedSpace F) ℂ) (g : (Fin N → Af F) → ℂ)
    (hg : g ∈ GlobalTheory.WeilM.SB (Fin N → Af F)) :
    ∃ U : AddSubgroup (VA F N), IsOpen (U : Set (VA F N)) ∧ ∀ u ∈ U, inf u.1 = 0 → inf u.2 = 0 →
      GlobalTheory.WeilM.schr ψ u (GlobalTheory.WeilM.pureA F f g) = GlobalTheory.WeilM.pureA F f g := by sorry

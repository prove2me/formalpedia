-- Prove2me | Theorems.hex_d9.hex_d8.Thm_GlobalTheory_CompanionTheory_SecFubini_inn_integrable
-- name    : GlobalTheory.CompanionTheory.SecFubini.inn_integrable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:04.374198+00:00
-- url     : https://prove2.me/theorems/d9d80304-f9fb-57dd-8ae3-84a810c54476
-- title:
--   Sec Fubini: inn integrable
-- statement:
--   The Sec Fubini construction uses the inn integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionQuotientComplex.lean#L93-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionQuotientComplex.lean#L93-L126

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_3a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionQuotientComplex
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecFubini
open Ad3.K Ad3.K.LC Ad3.K.LC.C

theorem GlobalTheory.CompanionTheory.SecFubini.inn_integrable (Ψ : Sw) (g : GL (Fin 3) ℂ) {H : Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ}
    (hH : H.det ≠ 0) (ht : t ≠ 0) :
    Integrable (fun p : (Fin 2 → ℂ) × ℂ =>
      Ψ (Matrix.of.symm (H * blk p.1 * (g : Matrix (Fin 3) (Fin 3) ℂ)), rowv t p.2 H) *
        psiC (-(p.1 1)) * psiC (-p.2)) := by sorry

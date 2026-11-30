-- Prove2me | Theorems.hex_73.hex_e6.Thm_GlobalTheory_CompanionTheory_SatakeBound_exists_integer_psi_mul_ne_one
-- name    : GlobalTheory.CompanionTheory.SatakeBound.exists_integer_psi_mul_ne_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:51:35.630279+00:00
-- url     : https://prove2.me/theorems/73e651cb-4e5c-5483-a5c3-18b8418a8392
-- title:
--   Satake Bound: exists integer psi mul ne one
-- statement:
--   The Satake Bound construction uses the exists integer psi mul ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalityOfLatticeCharacter.lean#L9-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalityOfLatticeCharacter.lean#L9-L41

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalityOfLatticeCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.JacquetShalikaLocal
open MeasureTheory ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.SatakeBound.exists_integer_psi_mul_ne_one {ψ : AddChar F ℂ} (hψ : PsiOK ψ) {b : F}
    (hb : b ∉ (valuation F).integer) :
    ∃ t ∈ (valuation F).integer, ψ (t * b) ≠ 1 := by sorry

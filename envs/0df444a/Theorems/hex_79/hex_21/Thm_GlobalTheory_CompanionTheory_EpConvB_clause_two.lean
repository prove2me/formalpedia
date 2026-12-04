-- Prove2me | Theorems.hex_79.hex_21.Thm_GlobalTheory_CompanionTheory_EpConvB_clause_two
-- name    : GlobalTheory.CompanionTheory.EpConvB.clause_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:40:43.681476+00:00
-- url     : https://prove2.me/theorems/79214cbc-d213-50d4-8de0-4ff379706a1a
-- title:
--   Ep Conv B: clause two
-- statement:
--   The Ep Conv B construction uses the clause two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneAddInvPowMulRpowLe.lean#L538-L613
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneAddInvPowMulRpowLe.lean#L538-L613

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Definitions.hex_db.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAdeleWeight
import Definitions.hex_05.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtra
import Definitions.hex_bb.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneAddInvPowMulRpowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpConvB
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup PositivityTheory.RgEis
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EpConvB.clause_two {Ψ : (ι → 𝔸[K]) → ℂ} (hΨ : Ψ ∈ GJMatrix.schwartzBruhatPi K ι) (x : ℝ)
    (C : Set (GL ι 𝔸[K])) (hx : max 1 (Fintype.card ι : ℝ) < x) (hC : IsCompact C) :
    ∃ u : Projectivization K (ι → K) → ℝ, Summable u ∧ ∀ m ∈ C, ∀ l,
      ∫ t : IdeleGroup K, ‖Ψ ((t : 𝔸[K]) • ((m : Matrix ι ι 𝔸[K]) *ᵥ ratV l.rep))‖ *
        (ideleModule K t : ℝ) ^ x ∂ideleMeasure K ≤ u l := by sorry

-- Prove2me | Theorems.hex_be.hex_4a.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_ChartBij_chart_bijective
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.ChartBij.chart_bijective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:49:31.096513+00:00
-- url     : https://prove2.me/theorems/be4a4695-dabc-50dd-ae51-55bd26d09b42
-- title:
--   Chart Bij: chart bijective
-- statement:
--   The Chart Bij construction uses the chart bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ToConeSurjective.lean#L131-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ToConeSurjective.lean#L131-L145

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_e3.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToConeSurjective
import Theorems.hex_42.hex_82.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_wv_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.ChartBij
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
variable {n d : ℕ}

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.ChartBij.chart_bijective {K : Type} [Field K] {n d : ℕ} (k : Fin d) :
    Function.Bijective (MvPolynomial.aeval (R := K)
      (fun e : E n d => mon K (wv k e) (wv_mem (Finset.mem_singleton_self k) e)) : Bp K n d →ₐ[K] R0 K n d {k}) := by sorry

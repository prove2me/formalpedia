-- Prove2me | Theorems.hex_c7.hex_03.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_FreeOm_neg_cS_mem
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.FreeOm.neg_cS_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:53:42.714916+00:00
-- url     : https://prove2.me/theorems/c703f43f-bc38-531f-ad9e-15437e94007d
-- title:
--   Free Om: neg c S mem
-- statement:
--   The Free Om construction uses the neg c S mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KaehlerFreeConeRing.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KaehlerFreeConeRing.lean#L57-L66

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMulPowEqIncl
import Definitions.hex_4d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolyEqPolyEquiv
import Definitions.hex_e3.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToConeSurjective
import Definitions.hex_0f.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KaehlerFreeConeRing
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.FreeOm
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
variable {K : Type} [Field K] {n d : ℕ}

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.FreeOm.neg_cS_mem {k : Fin d} {S : Finset (Fin d)} (hk : k ∈ S) :
    -(cS k S : Gam n d) ∈ (cone S : AddSubmonoid (Gam n d)) := by sorry

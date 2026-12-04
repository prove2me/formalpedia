-- Prove2me | Theorems.hex_d1.hex_5a.Thm_GlobalTheory_CompanionTheory_LatGal_map_mem_sub_of_mul
-- name    : GlobalTheory.CompanionTheory.LatGal.map_mem_sub_of_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:21:13.571232+00:00
-- url     : https://prove2.me/theorems/d15a238b-a8f3-58cb-9675-2fad413af978
-- title:
--   Lat Gal: map mem sub of mul
-- statement:
--   The Lat Gal construction uses the map mem sub of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaloisPreservesLatticeSub.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaloisPreservesLatticeSub.lean#L13-L31

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_f2.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisPreservesLatticeSub
import Theorems.hex_d3.hex_3d.Thm_GroundTheory_PAdicHodge_IsAdicSum_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatGal

theorem GlobalTheory.CompanionTheory.LatGal.map_mem_sub_of_mul {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
    (g : B →+* B) (s : W → W) (hs : ∀ w, g (f w) = f (s w)) (u : W) (hu : s ξ = u * ξ) :
    ∀ x ∈ sub f ξ l M, g x ∈ sub f ξ l M := by sorry

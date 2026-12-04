-- Prove2me | Theorems.hex_99.hex_65.Thm_GlobalTheory_CompanionTheory_CompIsoProof_continuous_glMap
-- name    : GlobalTheory.CompanionTheory.CompIsoProof.continuous_glMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:37:16.001938+00:00
-- url     : https://prove2.me/theorems/99650403-6056-50b0-8910-a2ff39761cc8
-- title:
--   Comp Iso Proof: continuous gl Map
-- statement:
--   The Comp Iso Proof construction uses the continuous gl Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCoordinate.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCoordinate.lean#L11-L14

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_5e.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoordinate
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompIsoProof

theorem GlobalTheory.CompanionTheory.CompIsoProof.continuous_glMap {R S : Type} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S]
    (f : R →+* S) (hf : Continuous f) (a : ℕ) :
    Continuous (GeneralLinearGroup.map f : GL (Fin a) R →* GL (Fin a) S) := by sorry

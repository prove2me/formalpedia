-- Prove2me | Theorems.hex_52.hex_7f.Thm_GlobalTheory_CompanionTheory_Casselman_hecke_dominant_mul_abstract
-- name    : GlobalTheory.CompanionTheory.Casselman.hecke_dominant_mul_abstract
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:59:19.056269+00:00
-- url     : https://prove2.me/theorems/527ff6f4-e489-529a-9ccc-10d299e1afea
-- title:
--   Casselman: hecke dominant mul abstract
-- statement:
--   The Casselman construction uses the hecke dominant mul abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasselmanFirstProperty.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasselmanFirstProperty.lean#L12-L29

import Mathlib
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_92.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCosetRepsUnipotentStatement
import Definitions.hex_56.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorCosetFormulaStatement
import Definitions.hex_f5.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasselmanFirstProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Casselman

theorem GlobalTheory.CompanionTheory.Casselman.hecke_dominant_mul_abstract (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    PositivityTheory.SphericalProduct.A1 G := by sorry

-- Prove2me | Theorems.hex_b6.hex_2e.Thm_GlobalTheory_CompanionTheory_Cass_jacquet_projection_hecke_intertwines
-- name    : GlobalTheory.CompanionTheory.Cass.jacquet_projection_hecke_intertwines
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:58:11.050162+00:00
-- url     : https://prove2.me/theorems/b62ef319-ee02-5b63-8c5b-b86e04004d50
-- title:
--   Cass: jacquet projection hecke intertwines
-- statement:
--   The Cass construction uses the jacquet projection hecke intertwines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetProjectionHeckeHolds.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetProjectionHeckeHolds.lean#L9-L29

import Mathlib
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_92.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCosetRepsUnipotentStatement
import Definitions.hex_56.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorCosetFormulaStatement
import Definitions.hex_9a.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetProjectionHeckeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Cass

theorem GlobalTheory.CompanionTheory.Cass.jacquet_projection_hecke_intertwines : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    PositivityTheory.SphericalProduct.A2 G := by sorry

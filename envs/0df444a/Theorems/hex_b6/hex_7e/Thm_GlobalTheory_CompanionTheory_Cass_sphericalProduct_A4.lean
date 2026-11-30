-- Prove2me | Theorems.hex_b6.hex_7e.Thm_GlobalTheory_CompanionTheory_Cass_sphericalProduct_A4
-- name    : GlobalTheory.CompanionTheory.Cass.sphericalProduct_A4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:59:34.025902+00:00
-- url     : https://prove2.me/theorems/b67ea395-1e90-41e0-bc78-49fa74861b01
-- title:
--   Cass: spherical Product A4
-- statement:
--   The Cass construction uses the spherical Product A4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetLemmaHolds.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetLemmaHolds.lean#L10-L22

import Mathlib
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_a7.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjMemFixedPiN
import Definitions.hex_d7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetProjectionSurjectiveHoldsStatement
import Definitions.hex_2c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCharacterExistsUniqueStatement
import Definitions.hex_6e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetLemmaHolds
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

theorem GlobalTheory.CompanionTheory.Cass.sphericalProduct_A4 : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G], PositivityTheory.SphericalProduct.A4 G := by sorry

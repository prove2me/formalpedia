-- Prove2me | Theorems.hex_83.hex_19.Thm_GlobalTheory_T_casselman_first_property
-- name    : GlobalTheory.T.casselman_first_property
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:09:53.363898+00:00
-- url     : https://prove2.me/theorems/831983ce-f3ed-5e4b-a664-f716e541780c
-- title:
--   T: casselman first property
-- statement:
--   The T construction uses the casselman first property property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasselmanFirstPropertyStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasselmanFirstPropertyStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f5.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasselmanFirstProperty
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_12.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasselmanFirstPropertyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep PositivityTheory.SphericalProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.casselman_first_property : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G], PositivityTheory.SphericalProduct.A1 G := by sorry

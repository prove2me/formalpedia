-- Prove2me | Theorems.hex_ca.hex_0c.Thm_GlobalTheory_CompanionTheory_PlaneSA_plane
-- name    : GlobalTheory.CompanionTheory.PlaneSA.plane
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:29:19.851437+00:00
-- url     : https://prove2.me/theorems/ca0cbc89-2e86-5def-9b31-435c59de3857
-- title:
--   Plane SA: plane
-- statement:
--   The Plane SA construction uses the plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxHolds.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxHolds.lean#L43-L52

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_7d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlanePropOfAllStrongApproxStatement
import Definitions.hex_4f.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CmExtensionImaginaryGeneratorStatement
import Definitions.hex_6e.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApproxStatement
import Definitions.hex_5b.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIsotropicSplitAllPlacesStatement
import Definitions.hex_0b.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlacesStatement
import Definitions.hex_2a.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrongApproxClosureMulStatement
import Definitions.hex_2e.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportClosureRegularTraceStatement
import Definitions.hex_0f.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjClosureStatement
import Definitions.hex_0c.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureConjugationInvariantStatement
import Definitions.hex_2b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA

theorem GlobalTheory.CompanionTheory.PlaneSA.plane : Sa2.PropPlane := by sorry

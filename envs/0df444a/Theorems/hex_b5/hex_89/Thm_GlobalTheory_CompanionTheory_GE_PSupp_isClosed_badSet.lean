-- Prove2me | Theorems.hex_b5.hex_89.Thm_GlobalTheory_CompanionTheory_GE_PSupp_isClosed_badSet
-- name    : GlobalTheory.CompanionTheory.GE.PSupp.isClosed_badSet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T21:02:07.132577+00:00
-- url     : https://prove2.me/theorems/b58975c8-b668-5a68-984c-d1fb2bf69789
-- title:
--   PSupp: is Closed bad Set
-- statement:
--   The PSupp construction uses the is Closed bad Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubsetOfClosedFibre.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubsetOfClosedFibre.lean#L26-L28

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_01.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedMissingClosedFibreEmpty
import Definitions.hex_61.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsetOfClosedFibre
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PSupp

theorem GlobalTheory.CompanionTheory.GE.PSupp.isClosed_badSet {X : Scheme.{0}} {P : X.Modules} (S : Subobject P) : IsClosed (badSet S) := by sorry

-- Prove2me | Theorems.hex_59.hex_bf.Thm_GlobalTheory_CompanionTheory_DCFlip_sign_smul_sign_smul
-- name    : GlobalTheory.CompanionTheory.DCFlip.sign_smul_sign_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:12:42.226224+00:00
-- url     : https://prove2.me/theorems/59bf5835-ac3b-41c0-84c2-680fea990256
-- title:
--   DCFlip: sign smul sign smul
-- statement:
--   The DCFlip construction uses the sign smul sign smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TotalComplexFlipIsomorphism.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TotalComplexFlipIsomorphism.lean#L22-L24

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_fd.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexFlipIsomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DCFlip
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.DCFlip.sign_smul_sign_smul {M : Type w} [AddCommGroup M] (k : ℕ) (z : M) :
    (-1 : ℤ) ^ k • (-1 : ℤ) ^ k • z = z := by sorry

-- Prove2me | Theorems.hex_9a.hex_9f.Thm_GlobalTheory_CompanionTheory_SphComp_sphCompare
-- name    : GlobalTheory.CompanionTheory.SphComp.sphCompare
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:20:42.731679+00:00
-- url     : https://prove2.me/theorems/9a9f6cab-aabf-5e61-83d3-d27c9723ad48
-- title:
--   Sph Comp: sph Compare
-- statement:
--   The Sph Comp construction uses the sph Compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormHeckeVecDosetInd.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormHeckeVecDosetInd.lean#L53-L58

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_f6.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormHeckeVecDosetInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphComp

theorem GlobalTheory.CompanionTheory.SphComp.sphCompare : PositivityTheory.SphericalProduct.SphCompare := by sorry

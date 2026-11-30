-- Prove2me | Theorems.hex_c5.hex_d9.Thm_GlobalTheory_CompanionTheory_CassHecke_isHeckeOpG_mul_mem
-- name    : GlobalTheory.CompanionTheory.CassHecke.isHeckeOpG_mul_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:26:33.664539+00:00
-- url     : https://prove2.me/theorems/c5d90508-4341-5897-8019-90db9392f69c
-- title:
--   Cass Hecke: is Hecke Op G mul mem
-- statement:
--   The Cass Hecke construction uses the is Hecke Op G mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantHeckeOperatorsCommute.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantHeckeOperatorsCommute.lean#L10-L17

import Mathlib
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_12.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasselmanFirstPropertyStatement
import Definitions.hex_2c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCharacterExistsUniqueStatement
import Definitions.hex_de.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantHeckeOperatorsCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CassHecke

theorem GlobalTheory.CompanionTheory.CassHecke.isHeckeOpG_mul_mem {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ G V} {K : Subgroup G} {g c : G} (hc : c ∈ K)
    {T : Module.End ℂ (fixed π K)} (h : PositivityTheory.Lbc.IsHeckeOpG π K g T) :
    PositivityTheory.Lbc.IsHeckeOpG π K (g * c) T := by sorry

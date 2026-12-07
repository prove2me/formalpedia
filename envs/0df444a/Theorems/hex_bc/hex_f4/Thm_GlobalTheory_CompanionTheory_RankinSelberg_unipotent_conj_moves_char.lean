-- Prove2me | Theorems.hex_bc.hex_f4.Thm_GlobalTheory_CompanionTheory_RankinSelberg_unipotent_conj_moves_char
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.unipotent_conj_moves_char
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:32.358851+00:00
-- url     : https://prove2.me/theorems/bcf4b826-7211-5968-b94c-fa928e2b17b1
-- title:
--   Rankin Selberg: unipotent conj moves char
-- statement:
--   The Rankin Selberg construction uses the unipotent conj moves char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedWhittakerNewform.lean#L116-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedWhittakerNewform.lean#L116-L152

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_cd.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerNewform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinSelberg.unipotent_conj_moves_char : Ad3.R.U2 := by sorry

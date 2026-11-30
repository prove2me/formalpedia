-- Prove2me | Theorems.hex_bd.hex_82.Thm_P2M_GlobalTheory_CompanionTheory_RgEis_InMTopPf_natCast_apply__4ecbf5909ecb
-- name    : P2M_GlobalTheory_CompanionTheory_RgEis_InMTopPf_natCast_apply__4ecbf5909ecb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:31:08.687424+00:00
-- url     : https://prove2.me/theorems/bd823265-1b6d-5105-be83-1d884be44c3a
-- title:
--   P2 M Global Theory Companion Theory Rg Eis In MTop Pf nat Cast apply  4ecbf5909ecb: P2 M Global Theory Companion Theory Rg Eis In MTop Pf nat Cast apply  4ecbf5909ecb
-- statement:
--   The P2 M Global Theory Companion Theory Rg Eis In MTop Pf nat Cast apply  4ecbf5909ecb construction uses the P2 M Global Theory Companion Theory Rg Eis In MTop Pf nat Cast apply  4ecbf5909ecb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfForallInM.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfForallInM.lean#L65-L68

import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_35.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfForallInM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEis GlobalTheory.CompanionTheory.RgEis.InMTopPf
variable {k : Type} [Field k] [NumberField k]

theorem P2M_GlobalTheory_CompanionTheory_RgEis_InMTopPf_natCast_apply__4ecbf5909ecb (v : HeightOneSpectrum (𝓞 k)) (M : ℕ) :
    (M : FiniteAdeleRing (𝓞 k) k) v = (M : v.adicCompletion k) := by sorry

alias «GlobalTheory».«CompanionTheory».«RgEis».«InMTopPf».«natCast_apply'» := P2M_GlobalTheory_CompanionTheory_RgEis_InMTopPf_natCast_apply__4ecbf5909ecb

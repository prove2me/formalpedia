-- Prove2me | Theorems.hex_b8.hex_7a.Thm_GlobalTheory_CompanionTheory_EisTF_natCast_finiteAdele_apply
-- name    : GlobalTheory.CompanionTheory.EisTF.natCast_finiteAdele_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:01:32.911306+00:00
-- url     : https://prove2.me/theorems/b87ae717-1c3b-5310-8607-922a905bf1af
-- title:
--   Eis TF: nat Cast finite Adele apply
-- statement:
--   The Eis TF construction uses the nat Cast finite Adele apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatCastFiniteAdeleApply.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatCastFiniteAdeleApply.lean#L13-L21

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_6d.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatCastFiniteAdeleApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.RgEis PositivityTheory.RgEis.TF
open WithZero Multiplicative
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTF
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.EisTF.natCast_finiteAdele_apply (v : HeightOneSpectrum (𝓞 k)) (M : ℕ) :
    ((M : FiniteAdeleRing (𝓞 k) k) v) = (M : v.adicCompletion k) := by sorry

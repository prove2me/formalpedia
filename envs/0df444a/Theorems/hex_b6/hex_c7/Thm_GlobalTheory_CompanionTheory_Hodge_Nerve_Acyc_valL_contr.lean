-- Prove2me | Theorems.hex_b6.hex_c7.Thm_GlobalTheory_CompanionTheory_Hodge_Nerve_Acyc_valL_contr
-- name    : GlobalTheory.CompanionTheory.Hodge.Nerve.Acyc.valL_contr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:10:55.95471+00:00
-- url     : https://prove2.me/theorems/b6c7bdec-0390-5cee-a397-c7000f40a55f
-- title:
--   Acyc: val L contr
-- statement:
--   The Acyc construction uses the val L contr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoinducedNerveAcyclic.lean#L117-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoinducedNerveAcyclic.lean#L117-L119

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_47.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinducedNerveAcyclic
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve GlobalTheory.CompanionTheory.Hodge.Nerve.Acyc
variable {R : Type} [CommRing R] {P : Type} [SemilatticeInf P]

theorem GlobalTheory.CompanionTheory.Hodge.Nerve.Acyc.valL_contr (M : P → ModuleCat.{0} R) {n : ℕ} (f : NC (coind M) (n + 1)) (c : Fin (n + 1) ⥤ Pᵒᵖ) (b : P)
    (hb : b ≤ (c.obj (Fin.last n)).unop) :
    valL M c b hb (contr M f) = valL M (snoc c b hb) b (snoc_last_le c b hb) f := by sorry

-- Prove2me | Theorems.hex_74.hex_ba.Thm_GlobalTheory_IntegralityCompare_polFun_apply
-- name    : GlobalTheory.IntegralityCompare.polFun_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:02:18.846353+00:00
-- url     : https://prove2.me/theorems/74bae485-44c1-4000-b380-a50ee1f36033
-- title:
--   Integrality Compare: pol Fun apply
-- statement:
--   The Integrality Compare construction uses the pol Fun apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFunApply.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFunApply.lean#L19-L20

import Mathlib
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IntegralityCompare
open MvPolynomial

theorem GlobalTheory.IntegralityCompare.polFun_apply {K ι : Type} [CommRing K] {n : ℕ} (P : MvPolynomial (ι × Fin n × Fin n) K)
    (y : ι → Matrix (Fin n) (Fin n) K) : polFun P y = eval (fun k : ι × Fin n × Fin n => y k.1 k.2.1 k.2.2) P := by sorry

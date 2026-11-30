-- Prove2me | Theorems.hex_cf.hex_af.Thm_GlobalTheory_IntegralityCompare_map_twSubK
-- name    : GlobalTheory.IntegralityCompare.map_twSubK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:03:03.096361+00:00
-- url     : https://prove2.me/theorems/cfaff207-d2c8-405b-8d3f-b1331d2a92ac
-- title:
--   Integrality Compare: map tw Sub K
-- statement:
--   The Integrality Compare construction uses the map tw Sub K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EvalTwSubK.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EvalTwSubK.lean#L17-L23

import Mathlib
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_0c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalTwSubK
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
open MvPolynomial

theorem GlobalTheory.IntegralityCompare.map_twSubK {E K ι : Type} [Field E] [Field K] [Fintype ι] {n : ℕ}
    (t : ι → E →+* K) (M : GL (Fin n) E) (s : ι → ℤ) (P : MvPolynomial (ι × Fin n × Fin n) K)
    (φ : K →+* ℂ) :
    map φ (_root_.GlobalTheory.IntegralityCompare.twSubK t M s P) =
      _root_.GlobalTheory.IntegralityCompare.twSub (fun τ => φ.comp (t τ)) M s (map φ P) := by sorry

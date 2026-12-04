-- Prove2me | Theorems.hex_59.hex_d6.Thm_GlobalTheory_GO_EighthRoots_exists_plTie_model
-- name    : GlobalTheory.GO.EighthRoots.exists_plTie_model
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:10:37.220116+00:00
-- url     : https://prove2.me/theorems/59d6e97e-4db3-5f57-8ea1-8d4231824f55
-- title:
--   Eighth Roots: exists pl Tie model
-- statement:
--   The Eighth Roots construction uses the exists pl Tie model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFieldsOkEleven.lean#L243-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFieldsOkEleven.lean#L243-L249

import Mathlib
import Definitions.hex_1e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfCore
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.EighthRoots

theorem GlobalTheory.GO.EighthRoots.exists_plTie_model :
    ∃ (X : Fields) (p : ℕ), X.Ok ∧ X.f = 2 ∧ ∀ (m r : ℕ) (lam : X.Tau → DomWeight (m + 1)) (c : ℤ),
      ∃ (O Kf : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : Field Kf) (_ : Algebra O Kf)
        (P : Places p O Kf) (hm : P.m = m), P.r = r ∧ 0 < P.nV ∧
          ∃ T : PlTie X P, T.WtEq (congrArg (· + 1) hm.symm) lam c := by sorry

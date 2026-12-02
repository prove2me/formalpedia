-- Prove2me | Theorems.hex_7d.hex_81.Thm_GlobalTheory_EtC_WExactColim_exact_elt
-- name    : GlobalTheory.EtC.WExactColim.exact_elt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:27:19.057099+00:00
-- url     : https://prove2.me/theorems/7d81073d-e22e-59e1-8677-acc97fafd8a7
-- title:
--   WExact Colim: exact elt
-- statement:
--   The WExact Colim construction uses the exact elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WExactColimit.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WExactColimit.lean#L36-L40

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_cd.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreservesFilteredColimitsAddCommGrpIffElementsStatement
import Definitions.hex_6a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WExactColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.WExactColim

theorem GlobalTheory.EtC.WExactColim.exact_elt {T : Type 1} [Category.{0} T] (X : CosimplicialObject T) (F : T ⥤ AddCommGrpCat.{1}) (n : ℕ)
    (h : (altC X F).ExactAt (n + 1)) (w : (altC X F).X (n + 1)) (hw : (altC X F).d (n + 1) (n + 2) w = 0) :
    ∃ v : (altC X F).X n, (altC X F).d n (n + 1) v = w := by sorry

-- Prove2me | Theorems.hex_79.hex_29.Thm_GlobalTheory_IdemAdj_cptOn_val
-- name    : GlobalTheory.IdemAdj.cptOn_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:35:04.243592+00:00
-- url     : https://prove2.me/theorems/7929d5fb-d1f1-5cb2-a765-bd6da9c5e409
-- title:
--   Idem Adj: cpt On val
-- statement:
--   The Idem Adj construction uses the cpt On val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BarKHomSurjective.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BarKHomSurjective.lean#L48-L49

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_53.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BarKHomSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.IdemAdj
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.IdemAdj.cptOn_val (π : CuspSub E a) (k : Kinf E a) (φ : π.V) :
    (cptOn π k φ).1 = cptRep E a k φ.1 := by sorry

attribute [defeq] GlobalTheory.IdemAdj.cptOn_val

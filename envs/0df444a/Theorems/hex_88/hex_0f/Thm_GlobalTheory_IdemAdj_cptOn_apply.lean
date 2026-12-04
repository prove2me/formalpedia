-- Prove2me | Theorems.hex_88.hex_0f.Thm_GlobalTheory_IdemAdj_cptOn_apply
-- name    : GlobalTheory.IdemAdj.cptOn_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:35:12.629334+00:00
-- url     : https://prove2.me/theorems/880f696c-78c9-576d-8655-9671f3bb5c40
-- title:
--   Idem Adj: cpt On apply
-- statement:
--   The Idem Adj construction uses the cpt On apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BarKHomSurjective.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BarKHomSurjective.lean#L45-L46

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

theorem GlobalTheory.IdemAdj.cptOn_apply (π : CuspSub E a) (k : Kinf E a) (φ : π.V) :
    cptOn π k φ = π.op (.cpt k) φ := by sorry

attribute [defeq] GlobalTheory.IdemAdj.cptOn_apply

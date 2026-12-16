-- Prove2me | Theorems.hex_bd.hex_ff.Thm_GlobalTheory_TwV_unit_hform_one
-- name    : GlobalTheory.TwV.unit_hform_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T17:06:07.964352+00:00
-- url     : https://prove2.me/theorems/bdff35d3-b996-5ae0-b24d-13937287475d
-- title:
--   Tw V: unit hform one
-- statement:
--   The Tw V construction uses the unit hform one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RationalIsometryOrthonormalMatrixUnitary.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RationalIsometryOrthonormalMatrixUnitary.lean#L25-L26

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_aa.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalIsometryOrthonormalMatrixUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV
open Matrix
variable {E : Type} [Field E] {N : ℕ}

theorem GlobalTheory.TwV.unit_hform_one (σ : E →+* E) (x y : Fin N → E) : hform σ 1 x y = ∑ a, σ (x a) * y a := by sorry

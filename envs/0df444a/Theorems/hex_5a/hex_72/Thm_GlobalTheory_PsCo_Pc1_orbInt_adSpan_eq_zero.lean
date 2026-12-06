-- Prove2me | Theorems.hex_5a.hex_72.Thm_GlobalTheory_PsCo_Pc1_orbInt_adSpan_eq_zero
-- name    : GlobalTheory.PsCo.Pc1.orbInt_adSpan_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:06:04.531701+00:00
-- url     : https://prove2.me/theorems/5a72c906-8c4e-588d-9167-b269575bcbdb
-- title:
--   Pc1: orb Int ad Span eq zero
-- statement:
--   The Pc1 construction uses the orb Int ad Span eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbIntAdSpanEqZero.lean#L15-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbIntAdSpanEqZero.lean#L15-L46

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_bb.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffPolynomialConjugationDerivMemShapeSpan
import Definitions.hex_84.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoCoeffShapeSmoothCompactSupportStatement
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpGContinuousInv
import Definitions.hex_82.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryLieAlgebraMemIffEntriesStatement
import Definitions.hex_28.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryGroupHaarIsMulRightInvariantStatement
import Definitions.hex_76.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralZeroOfDerivativeAlongConjCurve
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbIntAdSpanEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Orb GlobalTheory.PsCo.Pc1
open Formalism.REAL (UJ KG toM expG inG)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1

theorem GlobalTheory.PsCo.Pc1.orbInt_adSpan_eq_zero : GlobalTheory.PsCo.Pc1.StOrbAd := by sorry

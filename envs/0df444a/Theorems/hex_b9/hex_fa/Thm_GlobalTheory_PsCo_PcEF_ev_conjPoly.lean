-- Prove2me | Theorems.hex_b9.hex_fa.Thm_GlobalTheory_PsCo_PcEF_ev_conjPoly
-- name    : GlobalTheory.PsCo.PcEF.ev_conjPoly
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:44.646838+00:00
-- url     : https://prove2.me/theorems/b9faa26f-1fdb-5c7c-aa7e-5da72ca97e6e
-- title:
--   Pc EF: ev conj Poly
-- statement:
--   The Pc EF construction uses the ev conj Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyOnKConj.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyOnKConj.lean#L15-L24

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_21.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyOnKConj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory.PsCo.Pc1 (Mat Poly ev)
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF

theorem GlobalTheory.PsCo.PcEF.ev_conjPoly {n : ℕ} (g : Mat n) (P : Poly n) : ev g (conjPoly n P) = conj (ev g P) := by sorry

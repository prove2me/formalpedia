-- Prove2me | Theorems.hex_6a.hex_0a.Thm_GlobalTheory_PsCo_PcEF_polyOnK_conj
-- name    : GlobalTheory.PsCo.PcEF.polyOnK_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:46:41.89572+00:00
-- url     : https://prove2.me/theorems/6a0a02a6-e2a1-59dd-91bd-042b6bc3cf72
-- title:
--   Pc EF: poly On K conj
-- statement:
--   The Pc EF construction uses the poly On K conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyOnKConj.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyOnKConj.lean#L26-L29

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_21.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyOnKConj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.PsCo.PcEF.polyOnK_conj {n : ℕ} {ε : Fin n → Bool} {f : Mat n → ℂ} (hf : PolyOnK ε f) :
    PolyOnK ε fun k => conj (f k) := by sorry

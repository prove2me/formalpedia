-- Prove2me | Theorems.hex_7a.hex_4f.Thm_GlobalTheory_Harm_thetaLetterEquiv_of_mem
-- name    : GlobalTheory.Harm.thetaLetterEquiv_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:56:22.715551+00:00
-- url     : https://prove2.me/theorems/7a4f6ca2-4270-447d-9d7a-fa3b0c12136d
-- title:
--   Harm: theta Letter Equiv of mem
-- statement:
--   The Harm construction uses the theta Letter Equiv of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L326-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L326-L329

import Mathlib
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open GlobalTheory GlobalTheory.Harm
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H)
  {l : Level H} (c : Coeff l) (n : ℕ)
variable {n}

theorem GlobalTheory.Harm.thetaLetterEquiv_of_mem {τ : E →+* ℂ} (h : InPsi H τ) (i : Fin (Dw.mult τ)) (k : Fin n) :
    thetaLetterEquiv Dw n ⟨τ, i, k⟩ = xVar ⟨τ, h⟩ (i.cast (mult_of_mem Dw h)) k := by sorry

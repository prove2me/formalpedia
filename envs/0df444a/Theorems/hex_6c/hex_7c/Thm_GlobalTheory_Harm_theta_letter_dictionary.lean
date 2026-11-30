-- Prove2me | Theorems.hex_6c.hex_7c.Thm_GlobalTheory_Harm_theta_letter_dictionary
-- name    : GlobalTheory.Harm.theta_letter_dictionary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:56:48.918073+00:00
-- url     : https://prove2.me/theorems/6c7cbddc-49db-530f-aeb4-a955c562ad56
-- title:
--   Harm: theta letter dictionary
-- statement:
--   The Harm construction uses the theta letter dictionary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L423-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L423-L442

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

theorem GlobalTheory.Harm.theta_letter_dictionary :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H)
      (c : Coeff l) (n : ℕ) [Fintype {τ : E →+* ℂ // InPsi H τ}],
      ∃ e : LtN Dw n ≃ GlobalTheory.Harm.Var {τ : E →+* ℂ // InPsi H τ} Dw.p Dw.q (Fin n),
        (∀ (Λ : GenLat E n) (P : MvPolynomial (LtN Dw n) c.F), P ∈ Formalism.L2.Pj.symO c Λ ↔
          MvPolynomial.rename e P ∈ GlobalTheory.Harm.symO Dw.p Dw.q
            (fun t : {τ : E →+* ℂ // InPsi H τ} => embF c t.1) Λ.La) ∧
        ∀ (a : (E →+* ℂ) × ℕ → ℕ),
          (∀ P : MvPolynomial (LtN Dw n) c.F, P ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate
            (InPsi H) (fun τ i => a (τ, i)) → P = 0) ∨
          ∃ (k : {τ : E →+* ℂ // InPsi H τ} → Fin Dw.p → ℕ)
            (k' : {τ : E →+* ℂ // InPsi H τ} → Fin Dw.q → ℕ),
            GlobalTheory.Harm.typeDegree k k' = DF Dw a ∧
            ∀ P : MvPolynomial (LtN Dw n) c.F, P ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate
              (InPsi H) (fun τ i => a (τ, i)) ↔
              MvPolynomial.rename e P ∈ GlobalTheory.Harm.rowHighest c.F k k' := by sorry

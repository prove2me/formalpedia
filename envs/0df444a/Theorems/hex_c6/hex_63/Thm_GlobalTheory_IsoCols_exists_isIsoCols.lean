-- Prove2me | Theorems.hex_c6.hex_63.Thm_GlobalTheory_IsoCols_exists_isIsoCols
-- name    : GlobalTheory.IsoCols.exists_isIsoCols
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:56.879487+00:00
-- url     : https://prove2.me/theorems/c663dd48-531b-59f6-828e-9145aef16086
-- title:
--   Iso Cols: exists is Iso Cols
-- statement:
--   The Iso Cols construction uses the exists is Iso Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqNegOne.lean#L194-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqNegOne.lean#L194-L242

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_bd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CharDepth GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.IsoCols
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E} {l : Level H}

theorem GlobalTheory.IsoCols.exists_isIsoCols (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (p : ℕ) [Fact p.Prime]
    (hp : ¬ IsUnit (p : T.V)) (τ : E →+* ℂ) {i n : ℕ} (g : Fin (2 * i) → Fin n) (hg : Function.Injective g) :
    ∃ B : Fin i → Fin n → T.V, IsIsoCols c T io p τ (Set.range g) B := by sorry

-- Prove2me | Theorems.hex_b5.hex_46.Thm_GlobalTheory_CompHt_isChowFormInt_linSubst
-- name    : GlobalTheory.CompHt.isChowFormInt_linSubst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:22:46.763929+00:00
-- url     : https://prove2.me/theorems/b546cc96-8b48-56c1-a9ce-99c79eda01b8
-- title:
--   Comp Ht: is Chow Form Int lin Subst
-- statement:
--   The Comp Ht construction uses the is Chow Form Int lin Subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L132-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L132-L169

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
variable {K : Type} [Field K] {N N' : ℕ}

theorem GlobalTheory.CompHt.isChowFormInt_linSubst {M : Matrix (Fin N) (Fin N') K} {P : Matrix (Fin N') (Fin N) K} (h : M * P = 1)
    (h' : P * M = 1) {I : Ideal (MvPolynomial (Fin N) K)} {I' : Ideal (MvPolynomial (Fin N') K)}
    (hI : ∀ g, g ∈ I' ↔ coordSubst M g ∈ I) {D δ : ℕ} {f : MvPolynomial (Fin (D + 1) × Fin N) K}
    (hf : IsChowFormInt I D δ f) : IsChowFormInt I' D δ (linSubst M f) := by sorry

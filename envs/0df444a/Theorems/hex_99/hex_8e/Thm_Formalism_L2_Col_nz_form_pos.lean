-- Prove2me | Theorems.hex_99.hex_8e.Thm_Formalism_L2_Col_nz_form_pos
-- name    : Formalism.L2.Col.nz_form_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:43:46.333158+00:00
-- url     : https://prove2.me/theorems/998e9b6c-39a8-54ec-bbeb-f6dbd729d1ba
-- title:
--   Col: nz form pos
-- statement:
--   The Col construction uses the nz form pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L111-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L111-L126

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {n : ℕ} [NeZero n] {SG : Finset (HeightOneSpectrum (𝓞 X.E))}

theorem Formalism.L2.Col.nz_form_pos (C : CoefPk X n (DecoSet X.E n ∅ SG)) (Λ : LevFam X.E X.K n SG) (hOk : (formGSD C Λ).Ok) (hX : X.Ok)
    (pos : Equiv.Perm (Fin n)) {r : ℕ} (bl : List ℕ) (i0 : Fin n) (hi : i0.val < r)
    (w1 w2 : SG) (hne : w2 ≠ w1) {g1 g2 : ℕ} (hg1 : g1.Prime) (hg2 : g2.Prime)
    (hgw1 : (g1 : 𝓞 X.E) ∈ w1.1.asIdeal) (hgw2 : (g2 : 𝓞 X.E) ∈ w2.1.asIdeal) (hb1 : 2 * X.f + 1 < g1)
    (hb2 : 2 * X.f + 1 < g2) (hΛ2 : (Λ w2).H ≤ uniUT n _ r bl) (hΛ1 : (Λ w1).H ≤ blockUT n _ r bl)
    (v : C.V) (hv : v ≠ 0)
    (hrho : ∀ (s : Equiv.Perm (Fin n)) (γ : UF X.E n), (∀ b : Fin n, b.val < r → s b = b) →
      (∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val) → ufGL X.E n γ = permGL X.E (pos * s * pos⁻¹) → C.rho γ v = v)
    (hchr : ∀ (s : Equiv.Perm (Fin n)) (h : ↥Λ.grp), (∀ b : Fin n, b.val < r → s b = b) →
      (∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val) → (∀ w, h.1 w = permGL _ s) → Λ.chr h = 1) :
    0 < finrank X.K (formGSD C Λ).EqFun := by sorry

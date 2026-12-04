-- Prove2me | Theorems.hex_5b.hex_35.Thm_Formalism_L2_Col_stabilizer_eq_scalar_mul_permMatrix
-- name    : Formalism.L2.Col.stabilizer_eq_scalar_mul_permMatrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:49:18.844726+00:00
-- url     : https://prove2.me/theorems/5b35361b-89f2-5ff7-9a58-08640d991d11
-- title:
--   Col: stabilizer eq scalar mul perm Matrix
-- statement:
--   The Col construction uses the stabilizer eq scalar mul perm Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L268-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L268-L400

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {n : ℕ} [NeZero n] {SG : Finset (HeightOneSpectrum (𝓞 X.E))}

theorem Formalism.L2.Col.stabilizer_eq_scalar_mul_permMatrix (hX : X.Ok) (pos : Equiv.Perm (Fin n)) {r : ℕ} (bl : List ℕ) (hr : 0 < r) (hn : r < n)
    (c : Fin n → 𝓞 X.E) (w1 w2 : SG) (hne : w2 ≠ w1) (hc0 : ∀ i : Fin n, i.val < r → c i ∉ w1.1.asIdeal)
    (hc : ∀ i i' : Fin n, i.val < r → i'.val < r → ∀ z : 𝓞 X.E, star ((z : 𝓞 X.E) : X.E) * ((z : 𝓞 X.E) : X.E) = 1 →
      c i' - z * c i ∈ w1.1.asIdeal → i' = i)
    {g1 : ℕ} (hg1 : g1.Prime) (hgw1 : (g1 : 𝓞 X.E) ∈ w1.1.asIdeal) (hb1 : 2 * X.f + 1 < g1)
    (γ : UF X.E n) (h : GLG X.E n SG) (h2 : h w2 ∈ blockUT n _ r bl) (h1 : h w1 ∈ blockUT n _ r bl)
    (e : (γ, h) • nzPt (v0Fr pos r c w1) = nzPt (v0Fr pos r c w1)) :
    ∃ (z : 𝓞 X.E) (s : Equiv.Perm (Fin n)), star ((z : 𝓞 X.E) : X.E) * ((z : 𝓞 X.E) : X.E) = 1 ∧
      (∀ b : Fin n, b.val < r → s b = b) ∧ (∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val) ∧
      (∀ i j : Fin n, ((ufGL X.E n γ : GL (Fin n) X.E) : Matrix (Fin n) (Fin n) X.E) i j =
        if i = (pos * s * pos⁻¹) j then algebraMap (𝓞 X.E) X.E z else 0) ∧
      ∀ (w : SG) (i j : Fin n), ((h w : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) i j =
        if i = s j then Ideal.Quotient.mk w.1.asIdeal z else 0 := by sorry

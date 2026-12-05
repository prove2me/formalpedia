-- Prove2me | Theorems.hex_da.hex_18.Thm_GlobalTheory_Mem_LiftForms_mtTie_of_clauses
-- name    : GlobalTheory.Mem.LiftForms.mtTie_of_clauses
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:50:58.388479+00:00
-- url     : https://prove2.me/theorems/da18eff7-6e24-50ab-8b00-a2e8c77fd42f
-- title:
--   Lift Forms: mt Tie of clauses
-- statement:
--   The Lift Forms construction uses the mt Tie of clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMtTieCoord.lean#L260-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMtTieCoord.lean#L260-L277

import Mathlib
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.Mem.LiftForms.mtTie_of_clauses (P : Subgroup G) (ψ : P →* D.what₂.LLˣ) (Zs : DefSub A.fam.amb) (tup : T → D.what₂.Tup)
    (e : ∀ (i : Fin D.R.m) (t : T), (Fin (lDim D A P ψ i t) → D.what₂.LL) ≃ₗ[D.what₂.LL] D.what₂.MtL (tup t) ((i : ℕ) + 1))
    (h2 : ∀ (i : Fin D.R.m) t x y,
      inner ℂ (D.what₂.jMt (tup t) ((i : ℕ) + 1) (e i t x)) (D.what₂.jMt (tup t) ((i : ℕ) + 1) (e i t y)) =
        D.what₂.embLL (hform ((A.fam.L i t).S.lvlH (A.fam.L i t).r (A.fam.lvlA P ψ).P (A.fam.lvlA P ψ).ψ) x y))
    (h3 : ∀ (i : Fin D.R.m) t x, D.what₂.eMt (tup t) ((i : ℕ) + 1) (D.what₂.jMt (tup t) ((i : ℕ) + 1) (e i t x)) =
      D.what₂.jMt (tup t) ((i : ℕ) + 1) (e i t
        ((A.fam.L i t).S.lvlOp (A.fam.L i t).r (A.fam.lvlA P ψ).P (A.fam.lvlA P ψ).ψ (idemOf A.X) *ᵥ x)))
    (h4 : ∀ (i : Fin D.R.m) t, Submodule.span (𝓞 D.what₂.LL)
        {x | D.what₂.jMt (tup t) ((i : ℕ) + 1) x ∈ (D.what₂.MtLat (tup t) ((i : ℕ) + 1)).carrier} =
      ((A.fam.L i t).S.lvlNab (A.fam.L i t).r (A.fam.lvlA P ψ).P (A.fam.lvlA P ψ).ψ).map
        ((e i t).toLinearMap.restrictScalars (𝓞 D.what₂.LL)))
    (h5 : ∀ (i : Fin D.R.m) t, Idx.Z0 D (tup t) ((i : ℕ) + 1) = Submodule.span ℂ (Set.range fun k =>
      D.what₂.jMt (tup t) ((i : ℕ) + 1) (e i t ((A.fam.L i t).lE (A.fam.lvlA P ψ) (Zs.Zl i t) *ᵥ Pi.single k 1)))) :
    MtTie D A P ψ Zs tup e := by sorry

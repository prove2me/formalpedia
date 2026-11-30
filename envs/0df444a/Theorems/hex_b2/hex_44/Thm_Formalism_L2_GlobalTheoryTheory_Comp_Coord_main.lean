-- Prove2me | Theorems.hex_b2.hex_44.Thm_Formalism_L2_GlobalTheoryTheory_Comp_Coord_main
-- name    : Formalism.L2.GlobalTheoryTheory.Comp.Coord.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:37:09.139716+00:00
-- url     : https://prove2.me/theorems/b244990b-3710-5586-9231-7ff49d24bff3
-- title:
--   Coord: main
-- statement:
--   The Coord construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemCompanion.lean#L117-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemCompanion.lean#L117-L140

import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_e4.hex_88.Def_Formalism_LocalToGlobal_GlobalTheory_MemCompanion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.Herm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable {hc : CMData F E} {S : HSpace E} {N : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Comp.Coord.main (K : Coord hc S n) (co : S.V ≃ₗ[E] (Fin N → E))
    (hco : ∀ x y, stdH E N (co x) (co y) = S.hT x y)
    {L : Submodule (𝓞 E) S.V} (hL : Submodule.IsLattice E L)
    {Λb : Submodule (𝓞 E) (n → E)} (hΛb : IsLat Λb) (g : GL n 𝒜)
    (hg : g ∈ UPts hc.sig K.J (FiniteAdeleRing (𝓞 F) F))
    (hyl : ∀ u : n → 𝒜, u ∈ hat F (K.lat L) ↔ ((g⁻¹ : GL n 𝒜) : Matrix n n 𝒜) *ᵥ u ∈ hat F Λb)
    {a : 𝓞 E} (ha : a ≠ 0) (hbase : Λb ⊔ Ideal.span {a} • dl hc.sig K.J Λb = K.lat S.L0) :
    ∃ Ln : SDLat E N,
      (∀ y, co y ∈ Ln.1 ↔ ∃ x ∈ L, ∃ b ∈ Formalism.HermitianLatticesTheory.dual S.hT L, y = x + (a : E) • b) ∧
      ∃ g' ∈ UstdAf hc N, Carries g' (K.StandardHermitianLattice co hco).1 Ln.1 ∧
        Matrix.GeneralLinearGroup.det g' = Matrix.GeneralLinearGroup.det g := by sorry

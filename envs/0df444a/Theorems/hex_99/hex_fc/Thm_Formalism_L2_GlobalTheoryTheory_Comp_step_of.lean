-- Prove2me | Theorems.hex_99.hex_fc.Thm_Formalism_L2_GlobalTheoryTheory_Comp_step_of
-- name    : Formalism.L2.GlobalTheoryTheory.Comp.step_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:37:43.776135+00:00
-- url     : https://prove2.me/theorems/99fc1ef3-c5d7-5e62-ae47-f9686abf4d4f
-- title:
--   Comp: step of
-- statement:
--   The Comp construction uses the step of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeConventionOfHermitian.lean#L41-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeConventionOfHermitian.lean#L41-L54

import Definitions.hex_e4.hex_88.Def_Formalism_LocalToGlobal_GlobalTheory_MemCompanion
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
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
variable {hc : CMData F E} {S : HSpace E}

theorem Formalism.L2.GlobalTheoryTheory.Comp.step_of (K : Coord hc S n) {N : ℕ} (co : S.V ≃ₗ[E] (Fin N → E))
    (hco : ∀ x y, stdH E N (co x) (co y) = S.hT x y) {cls : Type} (lat : cls → Submodule (𝓞 E) S.V)
    (hlat : ∀ c, Submodule.IsLattice E (lat c)) {Λb : Submodule (𝓞 E) (n → E)} (hΛb : IsLat Λb)
    (y : cls → GL n 𝒜) (hy : ∀ c, y c ∈ UPts hc.sig K.J (FiniteAdeleRing (𝓞 F) F))
    (hyl : ∀ c (u : n → 𝒜), u ∈ hat F (K.lat (lat c)) ↔ ((y c)⁻¹ : GL n 𝒜).1 *ᵥ u ∈ hat F Λb)
    {a : 𝓞 E} (ha : a ≠ 0) (hbase : Λb ⊔ Ideal.span {a} • dl hc.sig K.J Λb = K.lat S.L0) :
    ∃ L0 : SDLat E N, (∀ y, co y ∈ L0.1 ↔ y ∈ S.L0) ∧ ∀ c, ∃ Ln : SDLat E N,
      (∀ z, co z ∈ Ln.1 ↔ ∃ x ∈ lat c, ∃ b ∈ Formalism.HermitianLatticesTheory.dual S.hT (lat c), z = x + (a : E) • b) ∧
      ∃ g' ∈ UstdAf hc N, Carries g' L0.1 Ln.1 ∧ ∃ x : unitaryOneFiniteAdeles hc, IsDetOf hc x g' ∧
        Matrix.GeneralLinearGroup.det (x : GL (Fin 1) 𝒜) = Matrix.GeneralLinearGroup.det (y c) := by sorry

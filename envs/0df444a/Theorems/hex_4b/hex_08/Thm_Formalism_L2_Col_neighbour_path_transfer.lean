-- Prove2me | Theorems.hex_4b.hex_08.Thm_Formalism_L2_Col_neighbour_path_transfer
-- name    : Formalism.L2.Col.neighbour_path_transfer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:31:46.780049+00:00
-- url     : https://prove2.me/theorems/4b088b3a-b63e-5480-b3b4-59d1b99e50db
-- title:
--   Col: neighbour path transfer
-- statement:
--   The Col construction uses the neighbour path transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MemOfSmulMemOfAddEqOne.lean#L84-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MemOfSmulMemOfAddEqOne.lean#L84-L193

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem Formalism.L2.Col.neighbour_path_transfer {P Q : HeightOneSpectrum (𝓞 E)} (hneQ : conjPrime₂ Q ≠ Q) (hQP : Q ≠ P) (hQP' : Q ≠ conjPrime₂ P)
    {i j : ℕ} {N e M : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N) (huN : IsUnimodular (hStd E n) N)
    (huM : IsUnimodular (hStd E n) M) (h1 : IsHeckeNbr P.asIdeal i N e) (h2 : IsHeckeNbr Q.asIdeal j e M) :
    ∃ e' : Submodule (𝓞 E) (Sp E n), Submodule.IsLattice E e' ∧ IsUnimodular (hStd E n) e' ∧
      IsHeckeNbr Q.asIdeal j N e' ∧ (∀ R : HeightOneSpectrum (𝓞 E), R ≠ Q → R ≠ conjPrime₂ Q → SameAt R N e') ∧
      IsHeckeNbr P.asIdeal i e' M := by sorry

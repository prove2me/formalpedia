-- Prove2me | Theorems.hex_4c.hex_36.Thm_Formalism_L2_Col_topNeighbour_eq_glue
-- name    : Formalism.L2.Col.topNeighbour_eq_glue
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:31:25.953077+00:00
-- url     : https://prove2.me/theorems/4c361a1b-52de-5c75-b94e-d92a2ce45041
-- title:
--   Col: top Neighbour eq glue
-- statement:
--   The Col construction uses the top Neighbour eq glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NeighbourConjOfTopNeighbour.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NeighbourConjOfTopNeighbour.lean#L39-L44

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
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

theorem Formalism.L2.Col.topNeighbour_eq_glue (Q : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ Q ≠ Q) {N Z : Submodule (𝓞 E) (Sp E n)}
    (hN : Submodule.IsLattice E N) (huN : IsUnimodular (hStd E n) N) (huZ : IsUnimodular (hStd E n) Z)
    (h : IsHeckeNbr Q.asIdeal n N Z) :
    Z = (conjPrime₂ Q).asIdeal • N ⊔ (conjPrime₂ Q).asIdeal • dual (hStd E n) ((conjPrime₂ Q).asIdeal • N) := by sorry

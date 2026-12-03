-- Prove2me | Theorems.hex_c8.hex_5c.Thm_Formalism_L2_Col_dual_ideal_smul_le
-- name    : Formalism.L2.Col.dual_ideal_smul_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:32:34.78451+00:00
-- url     : https://prove2.me/theorems/c85cd889-a2dd-5055-81ad-dde690ecee03
-- title:
--   Col: dual ideal smul le
-- statement:
--   The Col construction uses the dual ideal smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NeighbourConjOfTopNeighbour.lean#L56-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NeighbourConjOfTopNeighbour.lean#L56-L65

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

theorem Formalism.L2.Col.dual_ideal_smul_le (Q : HeightOneSpectrum (𝓞 E)) {Z H : Submodule (𝓞 E) (Sp E n)}
    (huZ : IsUnimodular (hStd E n) Z) (huH : IsUnimodular (hStd E n) H) (h : Q.asIdeal • Z ≤ H) :
    (conjPrime₂ Q).asIdeal • H ≤ Z := by sorry

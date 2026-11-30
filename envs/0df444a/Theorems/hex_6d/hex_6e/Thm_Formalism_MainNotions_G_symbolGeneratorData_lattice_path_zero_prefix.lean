-- Prove2me | Theorems.hex_6d.hex_6e.Thm_Formalism_MainNotions_G_symbolGeneratorData_lattice_path_zero_prefix
-- name    : Formalism.MainNotions.G.symbolGeneratorData.lattice_path_zero_prefix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:05:16.763499+00:00
-- url     : https://prove2.me/theorems/6d6e0445-9be7-4a9e-9931-f43e9af3bf69
-- title:
--   symbol Generator Data: lattice path zero prefix
-- statement:
--   The symbol Generator Data construction uses the lattice path zero prefix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L48-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L48-L68

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_c0.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_CoeUntopDLeAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.symbolGeneratorData.lattice_path_zero_prefix {n N : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} (P : PPath n N LL B) :
    ∀ (s : ℕ) (hs : s < N + 1), (∀ i : Fin N, i.val < s → LL.vec i = true ∧ B i = 0) → P.mu ⟨s, hs⟩ = 0 := by sorry

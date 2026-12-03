-- Prove2me | Theorems.hex_cc.hex_91.Thm_EFXCounterex_Submodular_forced_not_EFX
-- name    : EFXCounterex.Submodular.forced_not_EFX
-- status  : Proved
-- author  : @LG
-- created : 2026-12-02T20:37:10.575152+00:00
-- url     : https://prove2.me/theorems/cc91a17d-2514-5742-bbbd-ab897c4d3241
-- title:
--   The forced allocation is not EFX for the final valuations
-- statement:
--   The unique forced allocation $Ay\mid BCCx\mid AB$ (up to relabelling) is not EFX for the final valuations $v$: the agent holding the bundle containing another agent's exceptional triple is envied after a single-good deletion, since that triple is valued $7$ above the envier's own pair value.
-- source:
--   Akrami et al. 2026, EFX Need Not Exist, arXiv:2604.18216v4; supporting obligations for Theorem 3.4 (p. 10), cf. https://prove2.me/theorems/869fefb0-0a8e-420e-b9c3-56c4603de2e4

import Mathlib
import Definitions.hex_19.hex_29.Def_LittleCharity_EFX_Setting
import Definitions.hex_ca.hex_32.Def_EFXCounterex_Submodular_Setting
import Definitions.hex_4e.hex_a2.Def_EFXCounterex_Submodular_Instance

namespace EFXCounterex.Submodular
theorem forced_not_EFX :
    ∀ X : Fin 3 → Finset (Fin 8), IsForcedAllocation X → ¬ LittleCharity.EFX.IsEFX v X := by sorry
end EFXCounterex.Submodular

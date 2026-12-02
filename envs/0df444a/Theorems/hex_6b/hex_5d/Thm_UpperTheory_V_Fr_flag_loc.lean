-- Prove2me | Theorems.hex_6b.hex_5d.Thm_UpperTheory_V_Fr_flag_loc
-- name    : UpperTheory.V.Fr.flag_loc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:49:48.993135+00:00
-- url     : https://prove2.me/theorems/6b5d3d87-faab-5a45-867d-da282762f812
-- title:
--   Fr: flag loc
-- statement:
--   The Fr construction uses the flag loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/FlagLoc.lean#L21-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/FlagLoc.lean#L21-L45

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_OrdExt
import Definitions.hex_97.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LagTriangular
import Definitions.hex_97.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LagNeZero
import Definitions.hex_08.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CoiConjSingle
import Definitions.hex_3b.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FlagLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.flag_loc :
    ∀ {H C : Type} [Group H] [CommRing C] [IsLocalRing C] {n : ℕ} (r : H →* Matrix (Fin n) (Fin n) C) (ψ : Fin n → H →* Cˣ) (g₀ : H), (∀ i j, i ≠ j → IsUnit ((ψ i g₀ : C) - ψ j g₀)) → ((r g₀).map (residue C)).charpoly = ∏ i, (Polynomial.X - Polynomial.C (residue C (ψ i g₀))) → (∀ g, ordProd r (fun i s => (ψ i s : C)) g = 0) → UpperTheory.V.W.HasFlag r.toHomUnits ψ := by sorry

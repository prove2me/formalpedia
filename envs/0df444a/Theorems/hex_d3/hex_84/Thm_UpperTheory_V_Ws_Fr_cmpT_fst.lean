-- Prove2me | Theorems.hex_d3.hex_84.Thm_UpperTheory_V_Ws_Fr_cmpT_fst
-- name    : UpperTheory.V.Ws.Fr.cmpT_fst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:34:21.464139+00:00
-- url     : https://prove2.me/theorems/d384c150-c42b-5ad0-97bc-7da69d82513b
-- title:
--   Fr: cmp T fst
-- statement:
--   The Fr construction uses the cmp T fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RedTanDefs.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RedTanDefs.lean#L77-L78

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_da.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FGe
import Definitions.hex_40.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws
open UpperTheory.V.Ws.Fr
variable {O Γ : Type} [CommRing O] [Group Γ] (Φ : Fr O Γ) {R : Type} [CommRing R]

theorem UpperTheory.V.Ws.Fr.cmpT_fst (m : Fin 4 → ℤ) (p : ℤ) (x : (Γ → M4 R) × (Φ.ι → M4 R)) (g : Γ) :
    (Φ.cmpT m p x).1 g = cmp m p (x.1 g) := by sorry

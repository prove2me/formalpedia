-- Prove2me | Theorems.hex_57.hex_ab.Thm_UpperTheory_V_Ws_Bl_cardP
-- name    : UpperTheory.V.Ws.Bl.cardP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:37:08.568104+00:00
-- url     : https://prove2.me/theorems/57abd0fe-6003-5582-a17b-23d2e48aa899
-- title:
--   Bl: card P
-- statement:
--   The Bl construction uses the card P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/BlockMatrixPlaces/CardP.lean#L5-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/BlockMatrixPlaces/CardP.lean#L5-L78

import Definitions.hex_11.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_BlockMatrixPlaces_BlockDiagonalOrdinaryGSpRep
import Definitions.hex_de.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_BlockMatrixPlaces_CardP
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Ws.Bl

theorem UpperTheory.V.Ws.Bl.cardP :
    ∀ (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)] (T : Type) [AddCommGroup T] [Module A T] [Module.Finite A T] [Module.Free A T] (P : Submodule A T), (∀ (a : A) (x : T), a ≠ 0 → a • x ∈ P → x ∈ P) → P ≠ ⊥ →
          ∀ n, Finite (T ⧸ lev A T n) ∧ n ≤ Nat.card (P.map (lev A T n).mkQ) := by sorry

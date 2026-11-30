-- Prove2me | Theorems.hex_6b.hex_54.Thm_UpperTheory_V_Ws_adicCont_units
-- name    : UpperTheory.V.Ws.adicCont_units
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:49:56.311608+00:00
-- url     : https://prove2.me/theorems/6b5471dd-068b-4b63-ab53-cf5491c44ba7
-- title:
--   Ws: adic Cont units
-- statement:
--   The Ws construction uses the adic Cont units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/NnDefs.lean#L49-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/NnDefs.lean#L49-L60

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_e6.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NnDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Ws

theorem UpperTheory.V.Ws.adicCont_units {G R : Type} [TopologicalSpace G] [CommRing R] (m : Ideal R) (f : G → Rˣ) :
    AdicCont m (fun g => ((f g : Rˣ) : R)) ↔
      ∀ N, IsLocallyConstant fun g => Units.map (Ideal.Quotient.mk (m ^ N) : R →* R ⧸ m ^ N) (f g) := by sorry

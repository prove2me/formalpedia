-- Prove2me | Theorems.hex_d0.hex_78.Thm_Formalism_L2_map_psiO_rs
-- name    : Formalism.L2.map_psiO_rs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:00:02.809614+00:00
-- url     : https://prove2.me/theorems/d0782f0d-2226-5696-9dfe-a510b29ea886
-- title:
--   L2: map psi O rs
-- statement:
--   The L2 construction uses the map psi O rs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L235-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L235-L249

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}

theorem Formalism.L2.map_psiO_rs (T : NormalizedLocalCompatibility D M) {j : ℕ} {w : D.what₂.places.Pl} {i : D.nd.Loc} (h : i ∈ D.nd.locs j w)
    (p : Submodule (FractionRing (D.nd.O i)) (TensorProduct (D.nd.O i) (FractionRing (D.nd.O i)) (D.nd.Mt i)))
    (q : Submodule (FractionRing (T.B.Oc j w)) (T.B.V j w))
    (hpq : ∀ y, y ∈ p ↔ T.Psi j w i h y ∈ q) (hq : ∀ z ∈ q, ∃ y, T.Psi j w i h y = z) :
    haveI := RingHomInvPair.of_ringEquiv (T.phO j w i h)
    (p.restrictScalars (D.nd.O i)).map (psiO T h) = q.restrictScalars (T.B.Oc j w) := by sorry

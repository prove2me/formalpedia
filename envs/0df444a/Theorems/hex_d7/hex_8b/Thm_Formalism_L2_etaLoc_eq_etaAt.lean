-- Prove2me | Theorems.hex_d7.hex_8b.Thm_Formalism_L2_etaLoc_eq_etaAt
-- name    : Formalism.L2.etaLoc_eq_etaAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:49.764135+00:00
-- url     : https://prove2.me/theorems/d78bee9c-2bf6-55f0-ae2e-9e62555ec1db
-- title:
--   L2: eta Loc eq eta At
-- statement:
--   The L2 construction uses the eta Loc eq eta At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L365-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L365-L397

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

theorem Formalism.L2.etaLoc_eq_etaAt (T : NormalizedLocalCompatibility D M) (hstd : HeckeStdTw T.B) (hact : PsiAct T)
    {j : ℕ} {w : D.what₂.places.Pl} {i : D.nd.Loc} (h : i ∈ D.nd.locs j w)
    (G : Set (heckeAlg T.B j w →ₐ[T.B.Oc j w] T.B.Oc j w))
    (hG : ∀ x, x ∈ D.nd.Zgood i ↔ (T.ptX j w i h x).1 ∈ G) :
    D.nd.etaLoc i = NCov.etaAt (heckeAlg T.B j w) (latC T.B j w) G (D.what₂.places.resChar w) (T.mx j w i) := by sorry

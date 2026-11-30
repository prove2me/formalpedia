-- Prove2me | Theorems.hex_57.hex_70.Thm_Formalism_L2_etaC_eq_etaJ
-- name    : Formalism.L2.etaC_eq_etaJ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:46.463323+00:00
-- url     : https://prove2.me/theorems/5770c35f-096e-5e36-b597-3e586d396634
-- title:
--   L2: eta C eq eta J
-- statement:
--   The L2 construction uses the eta C eq eta J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L418-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L418-L424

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

theorem Formalism.L2.etaC_eq_etaJ (T : NormalizedLocalCompatibility D M) (hstd : HeckeStdTw T.B) (hact : PsiAct T)
    {j : ℕ} {w : D.what₂.places.Pl} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (hw : D.what₂.muAt w ≠ D.what₂.mu0)
    (G : Set (heckeAlg T.B j w →ₐ[T.B.Oc j w] T.B.Oc j w))
    (hG : ∀ i (h : i ∈ D.nd.locs j w) x, x ∈ D.nd.Zgood i ↔ (T.ptX j w i h x).1 ∈ G) :
    etaC T.B j w G = D.what₂.etaJ j w := by sorry

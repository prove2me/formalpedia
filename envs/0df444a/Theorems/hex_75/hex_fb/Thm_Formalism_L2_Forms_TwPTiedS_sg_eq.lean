-- Prove2me | Theorems.hex_75.hex_fb.Thm_Formalism_L2_Forms_TwPTiedS_sg_eq
-- name    : Formalism.L2.Forms.TwPTiedS.sg_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:59:33.103081+00:00
-- url     : https://prove2.me/theorems/75fb37e1-7828-52d3-a543-d9649f98d685
-- title:
--   Tw PTied S: sg eq
-- statement:
--   The Tw PTied S construction uses the sg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwSymP.lean#L77-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwSymP.lean#L77-L95

import Definitions.hex_75.hex_a0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSym
import Definitions.hex_98.hex_d0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwP
import Definitions.hex_f8.hex_d0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymP
import Theorems.hex_31.hex_ab.Thm_Formalism_L2_Forms_TwPTied_sg_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Forms
variable {D : D7} {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop}

theorem Formalism.L2.Forms.TwPTiedS.sg_eq {Tw : TwForms D} {T : Formalism.L2.Herm.TwChTied D inQ} {H : Formalism.L2.Herm.HermColsCh D} {J : Formalism.L2.Herm.TwChJointS T H}
    {F : ∀ u, FormsTiedSym D u (H.Ch u) (H.chOf u)} {W : TwFormsTiedS D Tw T J F} {Lv : SymmetricTwistedLevelData W} (P : TwPTiedS Lv)
    (u : D.what₂.Word) (μ : D.what₂.Tup) (hμ : μ ≠ D.what₂.mu0) :
    (Tw.fm u μ).sg = (D.fm u).sg := by sorry

-- Prove2me | Theorems.hex_52.hex_97.Thm_Formalism_L2_Forms_TwPTied_latT
-- name    : Formalism.L2.Forms.TwPTied.latT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:37:26.319912+00:00
-- url     : https://prove2.me/theorems/52974bf7-cbcb-5556-9500-b7ffaaf31c42
-- title:
--   Tw PTied: lat T
-- statement:
--   The Tw PTied construction uses the lat T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwP.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwP.lean#L63-L71

import Definitions.hex_0a.hex_43.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwPGen
import Definitions.hex_98.hex_d0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwP
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop}

theorem Formalism.L2.Forms.TwPTied.latT {Tw : TwForms D} {T : Formalism.L2.Herm.TwChTied D inQ} {F : ∀ u, FormsTied D u} {W : TwFormsTied D Tw T F}
    {Lv : TwistedLevelData W} (P : TwPTied Lv) (u : D.what₂.Word) (μ : D.what₂.Tup) (hμ : μ ≠ D.what₂.mu0) (w : D.what₂.places.Pl)
    (hw : D.what₂.places.resChar w = (D.mem u).A.T) (x : (Tw.fm u μ).ptLat.V) :
    x ∈ (Tw.fm u μ).SP w ↔
      ∀ (c : (Tw.fm u μ).clsP) (B : GL (Fin (D.R.N D.R.m - 1)) D.host.E),
        IsLocBasis (D.what₂.places.resChar w) ((P.cls u μ hμ).lat c : Set _) B →
        ∃ Pc ∈ IntSpan D w (Tw.fm u μ).sg, (P.val u μ hμ).eW ((Tw.fm u μ).ptEmb x) c =
          fnOf _ (shiftOf (sgTG (Tw.fm u μ))) (atInf (embT D) (B⁻¹ : GL (Fin (D.R.N D.R.m - 1)) D.host.E).1) Pc := by sorry

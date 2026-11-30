-- Prove2me | Theorems.hex_67.hex_ef.Thm_P2M_Formalism_L2_Pj_conjEmb_eq__26248f377665
-- name    : P2M_Formalism_L2_Pj_conjEmb_eq__26248f377665
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:58:02.707774+00:00
-- url     : https://prove2.me/theorems/67ef46c9-7263-5c12-a6d7-f9bb67349a72
-- title:
--   P2 M Formalism L2 Pj conj Emb eq  26248f377665: P2 M Formalism L2 Pj conj Emb eq  26248f377665
-- statement:
--   The P2 M Formalism L2 Pj conj Emb eq  26248f377665 construction uses the P2 M Formalism L2 Pj conj Emb eq  26248f377665 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrameExBor.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrameExBor.lean#L80-L82

import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
import Definitions.hex_56.hex_96.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameExBor
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} {g : ℕ}
  {e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)}
  {F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1)}
  {M : ModelsOf F r}

theorem P2M_Formalism_L2_Pj_conjEmb_eq__26248f377665 (τ : E →+* ℂ) : conjEmb τ = NumberField.ComplexEmbedding.conjugate τ := by sorry

alias «Formalism».«L2».«Pj».«conjEmb_eq'» := P2M_Formalism_L2_Pj_conjEmb_eq__26248f377665

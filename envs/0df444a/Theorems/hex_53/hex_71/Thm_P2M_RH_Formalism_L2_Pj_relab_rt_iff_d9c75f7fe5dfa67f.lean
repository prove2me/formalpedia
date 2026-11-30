-- Prove2me | Theorems.hex_53.hex_71.Thm_P2M_RH_Formalism_L2_Pj_relab_rt_iff_d9c75f7fe5dfa67f
-- name    : P2M_RH_Formalism_L2_Pj_relab_rt_iff_d9c75f7fe5dfa67f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:58:03.258136+00:00
-- url     : https://prove2.me/theorems/53718988-01a5-5d24-957b-13cdd301f90e
-- title:
--   P2 M RH Formalism L2 Pj relab rt iff d9c75f7fe5dfa67f: P2 M RH Formalism L2 Pj relab rt iff d9c75f7fe5dfa67f
-- statement:
--   The P2 M RH Formalism L2 Pj relab rt iff d9c75f7fe5dfa67f construction uses the P2 M RH Formalism L2 Pj relab rt iff d9c75f7fe5dfa67f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrameExBor.lean#L46-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrameExBor.lean#L46-L78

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
variable (c σ)

theorem P2M_RH_Formalism_L2_Pj_relab_rt_iff_d9c75f7fe5dfa67f (hσ : GoodEmb c σ) (τ' : E →+* ℂ) :
    relab c σ τ' (H.rt : E) = H.rt0 ↔ τ' (H.rt : E) = H.rt0 := by sorry

alias «Formalism».«L2».«Pj».«relab_rt_iff» := P2M_RH_Formalism_L2_Pj_relab_rt_iff_d9c75f7fe5dfa67f

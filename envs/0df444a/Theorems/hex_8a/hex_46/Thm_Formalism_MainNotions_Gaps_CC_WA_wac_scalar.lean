-- Prove2me | Theorems.hex_8a.hex_46.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_scalar
-- name    : Formalism.MainNotions.Gaps.CC.WA.wac_scalar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:37.087143+00:00
-- url     : https://prove2.me/theorems/8a4634bc-4887-5885-9ec8-60ab30c9ef55
-- title:
--   WA: wac scalar
-- statement:
--   The WA construction uses the wac scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountGenIn.lean#L433-L450
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountGenIn.lean#L433-L450

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG

theorem Formalism.MainNotions.Gaps.CC.WA.wac_scalar {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {n : Type} [Fintype n] [DecidableEq n] (σ : E →ₐ[F] E) (hσσ : ∀ e, σ (σ e) = e)
    (hθ : ∃ θ, σ θ ≠ θ) (v : HeightOneSpectrum (𝓞 F))
    (G : Matrix n n (E ⊗[F] v.adicCompletion F)) :
    ∃ l : E, l * σ l = 1 ∧
      IsUnit (1 + inclE (F := F) (v.adicCompletion F) (σ l) • G).det := by sorry

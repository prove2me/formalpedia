-- Prove2me | Theorems.hex_9d.hex_8e.Thm_Formalism_L2_Pj_nnKAt_depDataOf
-- name    : Formalism.L2.Pj.nnKAt_depDataOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:30:54.322456+00:00
-- url     : https://prove2.me/theorems/9d8ed5fd-2ace-5c88-af70-064a9c871a72
-- title:
--   Pj: nn KAt dep Data Of
-- statement:
--   The Pj construction uses the nn KAt dep Data Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L281-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L281-L290

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {D : D7}
variable (T : Core D) (EX : ErrX D) (Tn : ℕ+) (vd : ℕ → ℝ) (aL aF : ℕ → (D.host.E →+* ℂ) × ℕ → ℕ) (nW Dp Dm : ℕ → ℕ)

theorem Formalism.L2.Pj.nnKAt_depDataOf [StarRing (𝓞 D.host.E)] {LL : Type} [Field LL] [NumberField LL] [Algebra (𝓞 D.host.E) LL]
    (h : LawsM T) (hE : HalfEX T EX) (j : ℕ) :
    nnKAt (H := T.Q.H) (LL := LL) (depDataOf T EX Tn vd aL aF nW Dp Dm) j =
      ∏ i : Fin 2, algebraMap (𝓞 D.host.E) LL (EX.piG i) ^ Dp j * algebraMap (𝓞 D.host.E) LL (barE D (EX.piG i)) ^ Dm j := by sorry

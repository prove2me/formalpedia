-- Prove2me | Theorems.hex_54.hex_4e.Thm_P2M_Formalism_L2_Pj_QAt_FinKey_subA_sum__430a49f2eebf
-- name    : P2M_Formalism_L2_Pj_QAt_FinKey_subA_sum__430a49f2eebf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:07.584936+00:00
-- url     : https://prove2.me/theorems/544e5043-bc68-5328-bd39-9c4e449bac6e
-- title:
--   P2 M Formalism L2 Pj QAt Fin Key sub A sum  430a49f2eebf: P2 M Formalism L2 Pj QAt Fin Key sub A sum  430a49f2eebf
-- statement:
--   The P2 M Formalism L2 Pj QAt Fin Key sub A sum  430a49f2eebf construction uses the P2 M Formalism L2 Pj QAt Fin Key sub A sum  430a49f2eebf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/FinitePlaceArcs/ExistsCoeffNormOne.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/FinitePlaceArcs/ExistsCoeffNormOne.lean#L34-L37

import Definitions.hex_78.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_FinKey
import Definitions.hex_f9.hex_e2.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_ExistsCoeffNormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FreeQuotientRank MvPolynomial
open Formalism.L2.Pj.QAt.FinKey
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}

theorem P2M_Formalism_L2_Pj_QAt_FinKey_subA_sum__430a49f2eebf {K : Type} [Field K] (A : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) K)
    (τ : E →+* ℂ) (i l : Fin (Dw.mult τ)) :
    (∑ z : ArcLt Dw, C (subA A ⟨τ, i, l⟩ z) * (X z : MvPolynomial (ArcLt Dw) K)) =
      ∑ k : Fin (Dw.mult τ), C (A τ k l) * X ⟨τ, i, k⟩ := by sorry

alias «Formalism».«L2».«Pj».«QAt».«FinKey».«subA_sum'» := P2M_Formalism_L2_Pj_QAt_FinKey_subA_sum__430a49f2eebf

-- Prove2me | Theorems.hex_d7.hex_d8.Thm_P2M_Formalism_L2_Pj_QAt_FinKey_eval_bind___d361c314448c
-- name    : P2M_Formalism_L2_Pj_QAt_FinKey_eval_bind___d361c314448c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:05.45224+00:00
-- url     : https://prove2.me/theorems/d7d858e8-e34e-5052-86b3-62f61e2a9ecc
-- title:
--   P2 M Formalism L2 Pj QAt Fin Key eval bind   d361c314448c: P2 M Formalism L2 Pj QAt Fin Key eval bind   d361c314448c
-- statement:
--   The P2 M Formalism L2 Pj QAt Fin Key eval bind   d361c314448c construction uses the P2 M Formalism L2 Pj QAt Fin Key eval bind   d361c314448c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/FinitePlaceArcs/ExistsCoeffNormOne.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/FinitePlaceArcs/ExistsCoeffNormOne.lean#L11-L13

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

theorem P2M_Formalism_L2_Pj_QAt_FinKey_eval_bind___d361c314448c {σ τ R : Type} [CommRing R] (Y : τ → R) (g : σ → MvPolynomial τ R)
    (p : MvPolynomial σ R) : eval Y (bind₁ g p) = eval (fun x => eval Y (g x)) p := by sorry

alias «Formalism».«L2».«Pj».«QAt».«FinKey».«eval_bind₁'» := P2M_Formalism_L2_Pj_QAt_FinKey_eval_bind___d361c314448c

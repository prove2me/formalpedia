-- Prove2me | Theorems.hex_5f.hex_cf.Thm_P2M_Formalism_L2_Pj_QAt_FinKey_coeff_bind__scale_e6da089f1ec7
-- name    : P2M_Formalism_L2_Pj_QAt_FinKey_coeff_bind__scale_e6da089f1ec7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:12.622083+00:00
-- url     : https://prove2.me/theorems/5fcfd09b-6bbb-5c80-858b-b3cbe36e6f31
-- title:
--   P2 M Formalism L2 Pj QAt Fin Key coeff bind  scale e6da089f1ec7: P2 M Formalism L2 Pj QAt Fin Key coeff bind  scale e6da089f1ec7
-- statement:
--   The P2 M Formalism L2 Pj QAt Fin Key coeff bind  scale e6da089f1ec7 construction uses the P2 M Formalism L2 Pj QAt Fin Key coeff bind  scale e6da089f1ec7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/FinitePlaceArcs/FinKey.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/FinitePlaceArcs/FinKey.lean#L17-L28

import Definitions.hex_4b.hex_e2.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_FinAtOfStatement
import Definitions.hex_78.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_FinKey
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem P2M_Formalism_L2_Pj_QAt_FinKey_coeff_bind__scale_e6da089f1ec7 {ι R : Type} [CommRing R] (a : ι → R) (q : MvPolynomial ι R) (μ : ι →₀ ℕ) :
    coeff μ (bind₁ (fun x => C (a x) * X x) q) = (μ.prod fun x e => a x ^ e) * coeff μ q := by sorry

alias «Formalism».«L2».«Pj».«QAt».«FinKey».«coeff_bind₁_scale» := P2M_Formalism_L2_Pj_QAt_FinKey_coeff_bind__scale_e6da089f1ec7

-- Prove2me | Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
-- name    : P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:02:04.29437+00:00
-- url     : https://prove2.me/theorems/4fb3eed9-d510-5481-93fb-3a91ac80e90c
-- title:
--   P2 M Formalism L2 Pj regular  int b2f6c2b2cf1a: P2 M Formalism L2 Pj regular  int b2f6c2b2cf1a
-- statement:
--   The P2 M Formalism L2 Pj regular  int b2f6c2b2cf1a construction uses the P2 M Formalism L2 Pj regular  int b2f6c2b2cf1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ValSetAlgSubset.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ValSetAlgSubset.lean#L47-L54

import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_59.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegLaw
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo c}

theorem P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} (h : regular₂ Xo c U) {a n} (hd : Dom a n)
    {f : Rul Xo c} (hf : f ∈ cusp Xo c U a n)
    (h0 : ∀ la, ∀ v ∈ valSet Xo c (algCls Xo c) la, 0 ≤ v f) :
    ∀ la, ∀ v ∈ valSet Xo c (trivialClassCondition Xo c) la, 0 ≤ v f := by sorry

alias «Formalism».«L2».«Pj».«regular₂».«int» := P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a

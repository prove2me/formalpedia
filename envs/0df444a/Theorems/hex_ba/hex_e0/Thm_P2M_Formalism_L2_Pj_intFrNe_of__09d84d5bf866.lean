-- Prove2me | Theorems.hex_ba.hex_e0.Thm_P2M_Formalism_L2_Pj_intFrNe_of__09d84d5bf866
-- name    : P2M_Formalism_L2_Pj_intFrNe_of__09d84d5bf866
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:01:54.552759+00:00
-- url     : https://prove2.me/theorems/bae0ee2c-153b-4a04-9419-cf30140eb741
-- title:
--   P2 M Formalism L2 Pj int Fr Ne of  09d84d5bf866: P2 M Formalism L2 Pj int Fr Ne of  09d84d5bf866
-- statement:
--   The P2 M Formalism L2 Pj int Fr Ne of  09d84d5bf866 construction uses the P2 M Formalism L2 Pj int Fr Ne of  09d84d5bf866 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/IntAllProof.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/IntAllProof.lean#L100-L101

import Definitions.hex_b6.hex_3e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreProofs
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_75.hex_47.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsOfValILeOne
import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open scoped WithZero
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}

theorem P2M_Formalism_L2_Pj_intFrNe_of__09d84d5bf866 (hN : XoNumPt Xo c) (hL : LocFld) (hE : IntFrExt Xo c) : IntFrNe Xo c (algCls Xo c) := by sorry

alias «Formalism».«L2».«Pj».«intFrNe_of'» := P2M_Formalism_L2_Pj_intFrNe_of__09d84d5bf866

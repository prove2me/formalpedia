-- Prove2me | Theorems.hex_9c.hex_a6.Thm_Formalism_L2_Pj_LPb_pb_eq_JK
-- name    : Formalism.L2.Pj.LPb.pb_eq_JK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:50:40.499311+00:00
-- url     : https://prove2.me/theorems/9ca62ff7-6e6b-51eb-8dbb-fe7fd52580f6
-- title:
--   LPb: pb eq JK
-- statement:
--   The LPb construction uses the pb eq JK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LevelPb.lean#L136-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LevelPb.lean#L136-L200

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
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
open NumberField IsDedekindDomain Formalism.BasicNotions Polynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open Formalism.L2.Pj.LPb
variable (D : D7)

theorem Formalism.L2.Pj.LPb.pb_eq_JK {p : ℕ} (hp : SplitOK D p) (pb : HeightOneSpectrum (𝓞 D.host.K))
    (hpb : (p : 𝓞 D.host.K) ∈ pb.asIdeal) :
    ∃ e : ℤ, (p : ℤ) ∣ e ^ 2 - e + mE D ∧ IsCoprime (1 - 2 * e) (p : ℤ) ∧ pb.asIdeal = JK D p e := by sorry

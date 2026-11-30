-- Prove2me | Theorems.hex_85.hex_ae.Thm_Formalism_L2_Pj_kap_kapI
-- name    : Formalism.L2.Pj.kap_kapI
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:53:09.722238+00:00
-- url     : https://prove2.me/theorems/85ae4bf9-e0a2-5539-8b10-c0975fac6a6c
-- title:
--   Pj: kap kap I
-- statement:
--   The Pj construction uses the kap kap I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SatLeaves.lean#L505-L507
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SatLeaves.lean#L505-L507

import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Module
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {V : Type} [CommRing V]

theorem Formalism.L2.Pj.kap_kapI : (kapSat : tEpsG (𝟙 (Sp V)) ⟶ epsOver V V) ≫ kapI = 𝟙 _ := by sorry

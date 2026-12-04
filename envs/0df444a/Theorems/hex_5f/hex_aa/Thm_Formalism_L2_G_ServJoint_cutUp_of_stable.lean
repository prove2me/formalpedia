-- Prove2me | Theorems.hex_5f.hex_aa.Thm_Formalism_L2_G_ServJoint_cutUp_of_stable
-- name    : Formalism.L2.G.ServJoint.cutUp_of_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:15:00.296506+00:00
-- url     : https://prove2.me/theorems/5faa21da-c8e4-5209-b92f-8acc8c5309e0
-- title:
--   Serv Joint: cut Up of stable
-- statement:
--   The Serv Joint construction uses the cut Up of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/Cut.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/Cut.lean#L33-L45

import Definitions.hex_d6.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_JointServices
import Definitions.hex_51.hex_a0.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_Cut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint

theorem Formalism.L2.G.ServJoint.cutUp_of_stable (D : D7) (μ : D.what₂.Tup)
    (h : ∀ (a : 𝓞 D.what₂.LL), ∀ x ∈ (D.what₂.Mtilde μ).carrier, D.what₂.embLL (a : D.what₂.LL) • x ∈ (D.what₂.Mtilde μ).carrier) :
    CutUp D μ := by sorry

-- Prove2me | Theorems.hex_5c.hex_1b.Thm_Formalism_L2_Pj_DatAt_beta_symm
-- name    : Formalism.L2.Pj.DatAt.beta_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:51:13.130589+00:00
-- url     : https://prove2.me/theorems/5c1bc369-44b9-5e08-80b2-dc1f3beeaff4
-- title:
--   Dat At: beta symm
-- statement:
--   The Dat At construction uses the beta symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DataAtPointN3.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DataAtPointN3.lean#L48-L49

import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open Formalism.MainNotions.DIV.Cons (SCF intO)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
attribute [instance] DatAt.ring DatAt.dom DatAt.loc DatAt.ch0
open Formalism.L2.Pj.DatAt
variable {Y : Model Xo c β} {p : ℕ} {C : SCF p} {P : PointsOfFlagModel.PtC Y C}

theorem Formalism.L2.Pj.DatAt.beta_symm (A : DatAt Y P) (a b : A.Ylat) : A.beta a b = A.beta b a := by sorry

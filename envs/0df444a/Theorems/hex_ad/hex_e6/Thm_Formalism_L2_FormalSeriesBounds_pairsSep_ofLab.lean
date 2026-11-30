-- Prove2me | Theorems.hex_ad.hex_e6.Thm_Formalism_L2_FormalSeriesBounds_pairsSep_ofLab
-- name    : Formalism.L2.FormalSeriesBounds.pairsSep_ofLab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T11:22:12.658978+00:00
-- url     : https://prove2.me/theorems/ade61c80-9228-4617-a471-45ebfc8baa05
-- title:
--   Formal Series Bounds: pairs Sep of Lab
-- statement:
--   The Formal Series Bounds construction uses the pairs Sep of Lab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/HostTraceIdentity.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/HostTraceIdentity.lean#L123-L125

import Definitions.hex_cd.hex_d0.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieVal
import Definitions.hex_d4.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_HostTraceIdentity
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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds Formalism.L2.Pj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
variable {C : Type} [Field C] [CharZero C] {V : VF C}
variable {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} {Orb : Type} {d : ℕ} [NeZero d]

theorem Formalism.L2.FormalSeriesBounds.pairsSep_ofLab {C3 : IntChart T io y} {ι : T.Fr →+* C} {Y : FBChart C V (𝓞 E) (chD C3.ch)} {lab : Lab E Orb d}
    (ha : LabArith V io ι lab) (hg : LabGeo C3 ι Y lab) : PairsSep Y (pairOfLab ha hg) := by sorry

-- Prove2me | Theorems.hex_50.hex_c2.Thm_GlobalTheory_ChartBir_isIso_stalkMap_j
-- name    : GlobalTheory.ChartBir.isIso_stalkMap_j
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:43:10.753086+00:00
-- url     : https://prove2.me/theorems/50c25ca4-050a-5e33-9d49-7b6fccbc49d4
-- title:
--   Chart Bir: is Iso stalk Map j
-- statement:
--   The Chart Bir construction uses the is Iso stalk Map j property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StalkMapInjectiveBirational.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StalkMapInjectiveBirational.lean#L11-L28

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_b3.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushInvertibleOfDensePart
import Definitions.hex_0a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericStalkPointInInteriorStatement
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkMapInjectiveBirational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.ChartBir

theorem GlobalTheory.ChartBir.isIso_stalkMap_j {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Level H} {Xo : Moduli D l} {c : Coeff l} (Y : GMod Xo c) (u : Xo.XF c) : IsIso (Y.j.stalkMap u) := by sorry

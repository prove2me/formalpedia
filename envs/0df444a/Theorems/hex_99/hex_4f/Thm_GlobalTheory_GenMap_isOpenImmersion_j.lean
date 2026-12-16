-- Prove2me | Theorems.hex_99.hex_4f.Thm_GlobalTheory_GenMap_isOpenImmersion_j
-- name    : GlobalTheory.GenMap.isOpenImmersion_j
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:47:13.442483+00:00
-- url     : https://prove2.me/theorems/994f0ee2-d3ed-55af-b104-ed817e68890d
-- title:
--   Gen Map: is Open Immersion j
-- statement:
--   The Gen Map construction uses the is Open Immersion j property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericMapHolds.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericMapHolds.lean#L36-L41

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InjectiveOfFlat
import Definitions.hex_85.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlueSt
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabDescentOfFieldExtension
import Definitions.hex_2a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointOfFlatLocalStatement
import Definitions.hex_e6.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOfRefinedFanStatement
import Definitions.hex_a8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericMapHolds
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_80.hex_a5.Thm_GlobalTheory_SS_Ord_isOpenImmersion_j
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.GenMap

theorem GlobalTheory.GenMap.isOpenImmersion_j {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} (Y : Model Xo c (RingHom.id c.F)) : IsOpenImmersion Y.j := by sorry

-- Prove2me | Theorems.hex_be.hex_2b.Thm_GlobalTheory_EX_TwistAt_disjoint_conductorPlaces_excludedSet
-- name    : GlobalTheory.EX.TwistAt.disjoint_conductorPlaces_excludedSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:30:22.484652+00:00
-- url     : https://prove2.me/theorems/be2b8fda-9a84-5849-9a8e-3495449f3f14
-- title:
--   Twist At: disjoint conductor Places excluded Set
-- statement:
--   The Twist At construction uses the disjoint conductor Places excluded Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/DisjointConductorPlacesExcludedSet.lean#L385-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/DisjointConductorPlacesExcludedSet.lean#L385-L392

import Mathlib
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointConductorPlacesExcludedSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.EX.TwistAt.disjoint_conductorPlaces_excludedSet {L : SizeData₂ D} {nch : NChoice D} {xd : ThData D} {v0 : HeightOneSpectrum (𝓞 D.host.F)}
    {rep : ClassGroup (𝓞 D.host.K) → Ideal (𝓞 D.host.K)} (h : TwistAt L nch xd v0 rep) {w : D.what₂.places.Pl}
    (hw : D.what₂.muAt w ≠ D.what₂.mu0) : D.ntw.NonzeroIndexPlace (nch.twI w) ∧ Disjoint (nch.Q w) (D.ntw.S0 (nch.twI w)) := by sorry

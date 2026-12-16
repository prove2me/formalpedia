-- Prove2me | Theorems.hex_8f.hex_ae.Thm_GlobalTheory_Poinc_TraitUniq_isCN
-- name    : GlobalTheory.Poinc.TraitUniq.isCN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:57:06.76573+00:00
-- url     : https://prove2.me/theorems/8faea9ce-ef73-5dcb-9dc2-e226c9e4ee75
-- title:
--   Trait Uniq: is CN
-- statement:
--   The Trait Uniq construction uses the is CN property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitLatticesIsoFormsProportionalRamification.lean#L102-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitLatticesIsoFormsProportionalRamification.lean#L102-L102

import Mathlib
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationLineBundleUnifIso
import Definitions.hex_8c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnifPolarizationSquareIso
import Definitions.hex_b6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyProperExtension
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvr
import Definitions.hex_9f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericFibrePullbackSiegelTraitModelStatement
import Definitions.hex_14.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleTraitFibreEqUniversalStatement
import Definitions.hex_52.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitLatticesIsoFormsProportionalRamification
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_PolDeg_IsMumfordOf_isCN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.TraitUniq
variable {g n : ℕ} {o : Type} [CommRing o] {ζ : o} {F : SFam g n ζ}

theorem GlobalTheory.Poinc.TraitUniq.isCN (T : Trait F) : GlobalTheory.TorRef.IsCN T.V := by sorry

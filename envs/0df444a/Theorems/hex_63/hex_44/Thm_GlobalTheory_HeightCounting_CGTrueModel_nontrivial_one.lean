-- Prove2me | Theorems.hex_63.hex_44.Thm_GlobalTheory_HeightCounting_CGTrueModel_nontrivial_one
-- name    : GlobalTheory.HeightCounting.CGTrueModel.nontrivial_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:51:15.53056+00:00
-- url     : https://prove2.me/theorems/63448ed6-af1c-5bd3-ae7d-caeba1fce80b
-- title:
--   CGTrue Model: nontrivial one
-- statement:
--   The CGTrue Model construction uses the nontrivial one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotNonemptyZero.lean#L256-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotNonemptyZero.lean#L256-L259

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_f0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSteinberg_c89f3f0c88ae6baa
import Definitions.hex_6f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostEtaTildeCharacterExists
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_0a.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotIsobaricRigid
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotNonemptyZero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.CGTrueModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.CuspRep NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {D : D7} {T : GlobalTheory.RowTie.WDTie D.nd D.naut}

theorem GlobalTheory.HeightCounting.CGTrueModel.nontrivial_one (C : CGTrue hL D T) : Nontrivial (D.naut.CG 1) := by sorry

-- Prove2me | Theorems.hex_87.hex_d6.Thm_GlobalTheory_ShFam_Mumford_mumfordU_shimOf
-- name    : GlobalTheory.ShFam.Mumford.mumfordU_shimOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:40:06.736084+00:00
-- url     : https://prove2.me/theorems/87d65626-513a-5633-9757-b22f541f680b
-- title:
--   Mumford: mumford U shim Of
-- statement:
--   The Mumford construction uses the mumford U shim Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MumfordUShimOf.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MumfordUShimOf.lean#L33-L36

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_70.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeFormula
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Mumford

theorem GlobalTheory.ShFam.Mumford.mumfordU_shimOf : GlobalTheory.Published.MumfordProportionality → ∀ (D : D7) (A : Amb D) (F : SrcFam A) (L : CmList A)
    (C : CxSt D.what₂.LL) (K : CutSt C) (R : ResSt C) (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ))
    (ng : NgPkg) (k : Kits F L C jC ng) (w : Dat D (Lv A)), MumfordU (shimOf K R k w) := by sorry

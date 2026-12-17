-- Prove2me | Theorems.hex_78.hex_4d.Thm_P2M_GlobalTheory_ConstLat_EigenMinor_supN_add_le__b1d801bd2ae9
-- name    : P2M_GlobalTheory_ConstLat_EigenMinor_supN_add_le__b1d801bd2ae9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:41:01.909272+00:00
-- url     : https://prove2.me/theorems/784d608f-f615-5e36-9662-65f7c8f31cc4
-- title:
--   P2 M Global Theory Const Lat Eigen Minor sup N add le  b1d801bd2ae9: P2 M Global Theory Const Lat Eigen Minor sup N add le  b1d801bd2ae9
-- statement:
--   The P2 M Global Theory Const Lat Eigen Minor sup N add le  b1d801bd2ae9 construction uses the P2 M Global Theory Const Lat Eigen Minor sup N add le  b1d801bd2ae9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvalues.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvalues.lean#L71-L74

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_af.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequalityStatement
import Definitions.hex_00.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalizationNearDistinctEigenvalues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.EigenMinor
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ)
variable {w}

theorem P2M_GlobalTheory_ConstLat_EigenMinor_supN_add_le__b1d801bd2ae9 (hw : IsNonarchimedean w) {n : ℕ} (x y : Fin n → K) :
    supN w (x + y) ≤ max (supN w x) (supN w y) := by sorry

alias «GlobalTheory».«ConstLat».«EigenMinor».«supN_add_le'» := P2M_GlobalTheory_ConstLat_EigenMinor_supN_add_le__b1d801bd2ae9

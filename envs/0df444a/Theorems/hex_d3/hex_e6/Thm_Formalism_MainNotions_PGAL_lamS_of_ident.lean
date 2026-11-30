-- Prove2me | Theorems.hex_d3.hex_e6.Thm_Formalism_MainNotions_PGAL_lamS_of_ident
-- name    : Formalism.MainNotions.PGAL.lamS_of_ident
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:33:17.691817+00:00
-- url     : https://prove2.me/theorems/d3e6bfe6-47a2-5ec0-b76f-da5413e4c962
-- title:
--   PGAL: lam S of ident
-- statement:
--   The PGAL construction uses the lam S of ident property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GoodPartEigenspaceKernelSplitting.lean#L461-L497
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GoodPartEigenspaceKernelSplitting.lean#L461-L497

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PGAL
open Formalism.BasicNotions NumberField
attribute [instance] CjDat.iMt CjDat.iMti CjDat.iMtf CjDat.iMj CjDat.iMji CjDat.iMjf
variable (D : D7) (L : SizeData₂ D) (Z : DivX D) (Y : Loc D Z) (Cj : CjFam D)

theorem Formalism.MainNotions.PGAL.lamS_of_ident (C : ℝ) (hR : ThetaRationalityOverField D Z Y) (hA : ConjugateDatumSingularValueBound D L Cj C) (hI : EmbeddingIsometryIdentity D Z Y Cj)
    (s : D.what₂.LL →+* ℂ) (h : SameK D s) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (π : D.what₂.FT)
    (hne : D.what₂.isot j π ≠ ⊥) :
    ∃ lam : ℝ, 0 < lam ∧ IsLamS D Z Y j π s lam ∧
      |Real.log lam - InnerProductFormulaField.sumHk D j| ≤ C * D.R.f * (D.R.nV : ℝ) ^ 2 * InnerProductFormulaField.Lp D L := by sorry

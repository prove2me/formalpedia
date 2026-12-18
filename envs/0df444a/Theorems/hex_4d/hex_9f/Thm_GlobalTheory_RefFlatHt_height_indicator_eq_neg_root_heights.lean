-- Prove2me | Theorems.hex_4d.hex_9f.Thm_GlobalTheory_RefFlatHt_height_indicator_eq_neg_root_heights
-- name    : GlobalTheory.RefFlatHt.height_indicator_eq_neg_root_heights
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:42:40.439885+00:00
-- url     : https://prove2.me/theorems/4d9f4bae-7aa6-534c-97c2-735e53bee9b4
-- title:
--   Ref Flat Ht: height indicator eq neg root heights
-- statement:
--   The Ref Flat Ht construction uses the height indicator eq neg root heights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightIndicatorBounded.lean#L66-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightIndicatorBounded.lean#L66-L75

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_ed.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedBasePt
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_7f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootHeightLeAbelianHeight
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_5a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightDualAndLinearCombStatement
import Definitions.hex_de.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedBelowOffZeroLocusStatement
import Definitions.hex_1b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionsNonvanishingClosedPointsStatement
import Definitions.hex_4c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootCombinationRationalSectionUnitsStatement
import Definitions.hex_43.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightIndicatorBounded
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts GlobalTheory.ShFam.Pad
open CategoryTheory AlgebraicGeometry GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.Cartier
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RefFlatHt

theorem GlobalTheory.RefFlatHt.height_indicator_eq_neg_root_heights {D : D7} {O : Setup D} {H : Ht O.Y} (hH : O.HtIs H) (τ : D.what₂.Tau) (y : Pt O.s) :
    H.h0 (fun τ' _ => if τ' = τ then 1 else 0) y =
      -∑ i : Fin O.N, (O.root0 (compPt O.s y) ∅ (τ, i)).ht (basePt O.Φ y) := by sorry

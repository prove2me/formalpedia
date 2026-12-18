-- Prove2me | Theorems.hex_64.hex_82.Thm_GlobalTheory_FlatPoint_ht_det_eq
-- name    : GlobalTheory.FlatPoint.ht_det_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T06:41:14.376194+00:00
-- url     : https://prove2.me/theorems/6482bc34-4e39-50dc-93a7-21ead743370c
-- title:
--   Flat Point: ht det eq
-- statement:
--   The Flat Point construction uses the ht det eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothFunctionHeightWeightEstimate.lean#L91-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothFunctionHeightWeightEstimate.lean#L91-L100

import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_2b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedOfIsAlgPt
import Definitions.hex_26.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightDualAndLinearComb
import Definitions.hex_68.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetricStatement
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_9a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfDetSymSubLe
import Definitions.hex_93.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotMemPlaceholder
import Definitions.hex_30.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquidistributionAverageOverOrbit
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_0e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightWeightedFiberSumStatement
import Definitions.hex_8e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeightOffBoundaryDecompositionStatement
import Definitions.hex_f2.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantSymbolHeightRootSum
import Definitions.hex_cb.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFunctionHeightWeightEstimate
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card
import Theorems.hex_06.hex_99.Thm_GlobalTheory_ShFam_KitCheck_ht_det_eq
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
open MvPolynomial GlobalTheory.ArInt
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.Mean4O GlobalTheory.HermLB
open GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatPoint

theorem GlobalTheory.FlatPoint.ht_det_eq : ∀ (D : D7) (O : Setup D), O.Core → ∀ (A : SlopeTestRemainingChoices O.Y) (T : Real0 O.Y) (H : Ht O.Y), O.Reads A T H →
    ∀ (B : ℝ) (c : O.s.Comp) (τ : D.what₂.Tau) (b : (O.var c).X), IsClosed ({b} : Set (O.var c).X) →
    (O.Φ.C c).π b ∉ GlobalTheory.Toroidal.genBd O.s.T.Z →
    (adlOf (O.Φ.C c) (O.met.hm c) (detSym O.S.Dw (ArIn.ind (Pad.setB O.κ B)) none (DV.tauEmb D τ))).ht b =
      ∑ r : DV.Rt D.what₂.Tau O.N, (if r.1 = τ then (O.root0 c (GlobalTheory.FlagAr.setB O.Y B) r).ht b else 0) +
      (∑ σ : D.what₂.LL →+* ℂ, ∑ᶠ (z : Pts (O.var c) σ) (_ : under z = b),
          O.chg c none (fun σ' _ => if σ' = τ then (-1 : ℝ) else 0) σ z) /
        ((Module.finrank ℚ D.what₂.LL : ℝ) * (Nat.card {y : AlgPt (O.var c) // below y.1 = b} : ℝ)) := by sorry

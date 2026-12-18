-- Prove2me | Theorems.hex_66.hex_77.Thm_GlobalTheory_HodgeDegSum_deg_eq
-- name    : GlobalTheory.HodgeDegSum.deg_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:45:12.29751+00:00
-- url     : https://prove2.me/theorems/66771898-9df0-5ea3-9327-eb3e4fcfd8c7
-- title:
--   Hodge Deg Sum: deg eq
-- statement:
--   The Hodge Deg Sum construction uses the deg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterPolySumPowFibrePoint.lean#L429-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterPolySumPowFibrePoint.lean#L429-L468

import Mathlib
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_4e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterNumRedCloPull
import Definitions.hex_06.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterPolyHomog
import Definitions.hex_21.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegFlLamAPowVdmCl
import Definitions.hex_8f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDeterminantIso
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_e3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LbIsoDetAffDetOm
import Definitions.hex_d1.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseOfFlagCpt
import Definitions.hex_3d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentBaseDimEqCmTypeCardMulPq
import Definitions.hex_b6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodChernWeilOfGoodTopChernForm
import Definitions.hex_1d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToroidalFlagProportionalityOfGoodChernWeil
import Definitions.hex_75.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterPolySumPowFibrePoint
import Theorems.hex_6a.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_deg_eq
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_91.hex_41.Thm_GlobalTheory_FlatLine_FlatExists_deg_eq
import Theorems.hex_a1.hex_4b.Thm_GlobalTheory_ProjVar_Var_IsCurve_deg_eq
import Theorems.hex_f3.hex_06.Thm_GlobalTheory_ProjVar_Var_deg_eq
import Theorems.hex_fc.hex_0d.Thm_GlobalTheory_VB_IsVB_deg_eq
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegSum
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.Toroidal GlobalTheory.RootSum
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}

theorem GlobalTheory.HodgeDegSum.deg_eq (hG : GoodChernNumbers) {O : Setup D} {c : O.s.Comp} (M : DRBase O c) :
    (M.deg (genericPoint M.B) (dimGr D.what₂.Tau O.N O.j) : ℝ) = (Module.finrank ℚ D.what₂.LL : ℝ) *
      (O.var c).interPoly (fun x : DV.Rt D.what₂.Tau O.N => divOf (O.Φ.C c) (O.ex x))
        (lamA D.what₂.Tau O.N O.j ^ dimGr D.what₂.Tau O.N O.j * revPt D.what₂.Tau O.N O.j) := by sorry

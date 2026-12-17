-- Prove2me | Theorems.hex_d6.hex_dc.Thm_GlobalTheory_ClosedRefCurv_isOpen_nbhd
-- name    : GlobalTheory.ClosedRefCurv.isOpen_nbhd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:22:41.651799+00:00
-- url     : https://prove2.me/theorems/d6dcb5c4-6aba-5473-894f-d8390e755e51
-- title:
--   Closed Ref Curv: is Open nbhd
-- statement:
--   The Closed Ref Curv construction uses the is Open nbhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFormIsClosed.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFormIsClosed.lean#L27-L28

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_18.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmooth
import Definitions.hex_6d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombSmoothCurv
import Definitions.hex_a9.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFormIsClosed
import Theorems.hex_dd.hex_cf.Thm_GlobalTheory_ShFam_CombCurv_isOpen_nbhd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open AlgebraicGeometry CategoryTheory MeasureTheory Set GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.CxPts GlobalTheory.TrueGeo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ProjVar Formalism.L2.Pj Formalism.L2.Geo GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ClosedRefCurv
variable {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ} {ι : Type} [Fintype ι]

theorem GlobalTheory.ClosedRefCurv.isOpen_nbhd (Δ : ι → Y.Dv) (y : Pts Y σ) : IsOpen (nbhd Δ y) := by sorry

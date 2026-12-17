-- Prove2me | Theorems.hex_d6.hex_2c.Thm_GlobalTheory_T_theta_form_is_closed
-- name    : GlobalTheory.T.theta_form_is_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:39:38.677483+00:00
-- url     : https://prove2.me/theorems/d62ce76e-b0ea-51c1-891e-5ca7ce67dc1f
-- title:
--   T: theta form is closed
-- statement:
--   The T construction uses the theta form is closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFormIsClosedStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFormIsClosedStatement.lean#L14-L15

import Mathlib
import Definitions.hex_a9.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFormIsClosed
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_e4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFormIsClosedStatement
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.theta_form_is_closed : OnCore fun D O x _ => ∀ c (σ : D.what₂.LL →+* ℂ) (u : D.what₂.Tau → Fin O.N → ℝ), GlobalTheory.Published.IsClosedForm (AnRead.all (O.var c).str σ (O.var c).dim) (thW (refMet x O.Φ) c σ u) := by sorry

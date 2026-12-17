-- Prove2me | Theorems.hex_4e.hex_22.Thm_GlobalTheory_T_exists_rational_section_with_norms
-- name    : GlobalTheory.T.exists_rational_section_with_norms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:56:13.276665+00:00
-- url     : https://prove2.me/theorems/4e227dae-2140-5c1d-8c1b-559b305378c5
-- title:
--   T: exists rational section with norms
-- statement:
--   The T construction uses the exists rational section with norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalSectionWithNormsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalSectionWithNormsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_91.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSectionWithNorms
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_99.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSectionWithNormsStatement
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_rational_section_with_norms : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (M : HermLB V.p) (lg : ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → AlgPt Y → ℝ), Norms V M (fun _ => 1) (fun _ _ => 0) lg → ∃ (r : M.B.ι → V.X.functionFieldˣ) (hr : IsRatSec M.B r), NormsX V M lg r hr := by sorry

-- Prove2me | Theorems.hex_75.hex_38.Thm_GlobalTheory_CoverNorm_Isom_j_gen_specializes
-- name    : GlobalTheory.CoverNorm.Isom.j_gen_specializes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:05:15.11302+00:00
-- url     : https://prove2.me/theorems/75380335-5774-568d-8183-de65adb7a5a1
-- title:
--   Isom: j gen specializes
-- statement:
--   The Isom construction uses the j gen specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometricOfSameNorms.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometricOfSameNorms.lean#L37-L43

import Mathlib
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_9c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsomOfInducedHermitianBundles
import Definitions.hex_15.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalIsometryIsometricStatement
import Definitions.hex_3f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOfIntegralValuationBoundStatement
import Definitions.hex_b2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNorms
import Theorems.hex_13.hex_64.Thm_GlobalTheory_TrueGeo_SmallSec_j_gen_specializes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
open GlobalTheory GlobalTheory.CoverNorm GlobalTheory.CoverNorm.Isom
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.CoverNorm.Isom.j_gen_specializes (V : Cover Y) : V.j (genericPoint V.G) ⤳ genericPoint V.X := by sorry

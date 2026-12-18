-- Prove2me | Theorems.hex_ca.hex_45.Thm_GlobalTheory_CovCmp_cRead_of_gReads
-- name    : GlobalTheory.CovCmp.cRead_of_gReads
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:57:42.646019+00:00
-- url     : https://prove2.me/theorems/ca459e5e-c999-5516-bb70-4d2c159b08fc
-- title:
--   Cov Cmp: c Read of g Reads
-- statement:
--   The Cov Cmp construction uses the c Read of g Reads property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CovCmp.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CovCmp.lean#L28-L34

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_02.hex_ac.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CovCmp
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.VertForm
open GlobalTheory GlobalTheory.CovCmp
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.CovCmp.cRead_of_gReads (Q : TrueGeo.Model Y) [IsIntegral Q.X] (hQ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme Q.X)
    {v : HeightOneSpectrum (𝓞 F)} {L : LB Q.X} {s : L.ι → Q.X.functionFieldˣ} {l : TrueGeo.Ext v → AlgPt Y → ℝ}
    (h : GReads Q v L s l) : CRead (Mean4O.Cover.ofModel Q hQ) v L s l := by sorry

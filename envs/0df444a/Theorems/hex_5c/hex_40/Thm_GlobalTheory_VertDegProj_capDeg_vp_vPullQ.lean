-- Prove2me | Theorems.hex_5c.hex_40.Thm_GlobalTheory_VertDegProj_capDeg_vp_vPullQ
-- name    : GlobalTheory.VertDegProj.capDeg_vp_vPullQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:30:41.040965+00:00
-- url     : https://prove2.me/theorems/5c40cb1a-95b2-5faa-a558-9655b43fc8cd
-- title:
--   Vert Deg Proj: cap Deg vp v Pull Q
-- statement:
--   The Vert Deg Proj construction uses the cap Deg vp v Pull Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapDegreeFinitePullback.lean#L226-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapDegreeFinitePullback.lean#L226-L256

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_87.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatLocusCodimBoundStatement
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatCoverExtensionStatement
import Definitions.hex_c9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackTwistedSectionIsoStatement
import Definitions.hex_67.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackVerticalDivisorIsoStatement
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportPullbackEqPreimageStatement
import Definitions.hex_98.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetDimDropClosedStatement
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeFinitePullback
import Theorems.hex_85.hex_7f.Thm_GlobalTheory_Adelic_LinSys_comp_str
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_75.hex_4e.Thm_GlobalTheory_ZM_Amp_comp_str
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.Twist
open GlobalTheory GlobalTheory.VertDegProj
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.VertDegProj.capDeg_vp_vPullQ : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O),
    GlobalTheory.IsNormalScheme B.X → ∀ (B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B),
    f.relDim = 0 → 0 < f.fibreDeg 1 ∧ ∀ (d : B.VDivQ) (Q : PicSym B.X),
      B'.capDeg_vp p (GlobalTheory.Vert.Model.vPullQ f.comp_str d) (picSymPull f.f Q) =
        f.fibreDeg 1 * B.capDeg_vp p d Q := by sorry

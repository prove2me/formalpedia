-- Prove2me | Theorems.hex_77.hex_2c.Thm_GlobalTheory_FrameEventually_mk_eq_zero_iff
-- name    : GlobalTheory.FrameEventually.mk_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:55:52.43851+00:00
-- url     : https://prove2.me/theorems/772c5635-c399-58de-a123-18e2199cf63d
-- title:
--   Frame Eventually: mk eq zero iff
-- statement:
--   The Frame Eventually construction uses the mk eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FramesCompatibleEventuallyOfGerm.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FramesCompatibleEventuallyOfGerm.lean#L27-L31

import Mathlib
import Definitions.hex_4b.hex_95.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GCorCut
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_ed.hex_00.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrC
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_0f.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextCoeffSecondLinear
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Definitions.hex_1f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesCoeffEqZeroOfMulCoeffEqZero
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormEqZeroOfDiagExp
import Definitions.hex_ee.hex_68.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValCastProdAlong
import Definitions.hex_b0.hex_75.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FramesCompatibleEventuallyOfGerm
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff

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
open GlobalTheory GlobalTheory.FrameEventually
open MvPolynomial Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2b
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw FB)
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
variable {R : Type} [CommRing R] {ι : Type} {m : ℕ}

theorem GlobalTheory.FrameEventually.mk_eq_zero_iff (p : MvPolynomial ι R) :
    (Ideal.Quotient.mk _ p : Jet R ι m) = 0 ↔ ∀ e : ι →₀ ℕ, e.degree ≤ m → p.coeff e = 0 := by sorry

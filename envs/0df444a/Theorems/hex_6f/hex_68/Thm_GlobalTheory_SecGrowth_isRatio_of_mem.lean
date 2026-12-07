-- Prove2me | Theorems.hex_6f.hex_68.Thm_GlobalTheory_SecGrowth_isRatio_of_mem
-- name    : GlobalTheory.SecGrowth.isRatio_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:57:45.043488+00:00
-- url     : https://prove2.me/theorems/6f68a243-6355-5c5d-85ce-dee865e056c1
-- title:
--   Sec Growth: is Ratio of mem
-- statement:
--   The Sec Growth construction uses the is Ratio of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankGrowthLineBundleSectionsLeImageForms.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankGrowthLineBundleSectionsLeImageForms.lean#L64-L70

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_22.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfRingKrullDimConeIdeal
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_e9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegrality
import Definitions.hex_2b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSystemHilbertFunctionEqFinrankConePiece
import Definitions.hex_68.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatioMemValuationSubringAtGenericPoint
import Definitions.hex_fd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralConeRingOfForallValuationSubring
import Definitions.hex_8f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankGrowthLineBundleSectionsLeImageForms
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
open NumberField MvPolynomial GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.CompHt
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open AlgebraicGeometry Filter GlobalTheory.Twist GlobalTheory.Points
open GlobalTheory GlobalTheory.SecGrowth
variable {K V Ω : Type} [Field K] [AddCommGroup V] [Module K V] [Field Ω] [Algebra K Ω]

theorem GlobalTheory.SecGrowth.isRatio_of_mem {ev : V →ₗ[K] Ω} {τ : ℕ} {t w : Ω} (hw : w ∈ LinearMap.range ev) (hw0 : w ≠ 0)
    (ht : t / w ^ τ ∈ ratioSub ev) : DegCmp.IsRatio ev τ t := by sorry

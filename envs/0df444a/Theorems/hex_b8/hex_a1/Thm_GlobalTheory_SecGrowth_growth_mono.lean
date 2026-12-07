-- Prove2me | Theorems.hex_b8.hex_a1.Thm_GlobalTheory_SecGrowth_growth_mono
-- name    : GlobalTheory.SecGrowth.growth_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:58:40.357482+00:00
-- url     : https://prove2.me/theorems/b8a137c7-6f54-562f-a08e-d069e151d9fd
-- title:
--   Sec Growth: growth mono
-- statement:
--   The Sec Growth construction uses the growth mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankGrowthLineBundleSectionsLeImageForms.lean#L120-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankGrowthLineBundleSectionsLeImageForms.lean#L120-L124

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
variable {k : Type} [Field k] (S : LinSys k)

theorem GlobalTheory.SecGrowth.growth_mono (D : ℕ) {r r' : ℕ → ℕ∞} (h : ∀ τ, r τ ≤ r' τ) : growth D r ≤ growth D r' := by sorry

-- Prove2me | Theorems.hex_ad.hex_24.Thm_P2M_GlobalTheory_Dict_CoverFourier_root_mem__de900c755eac
-- name    : P2M_GlobalTheory_Dict_CoverFourier_root_mem__de900c755eac
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:12.038727+00:00
-- url     : https://prove2.me/theorems/ad24381a-a07a-515a-b23a-2056729d9393
-- title:
--   P2 M Global Theory Dict Cover Fourier root mem  de900c755eac: P2 M Global Theory Dict Cover Fourier root mem  de900c755eac
-- statement:
--   The P2 M Global Theory Dict Cover Fourier root mem  de900c755eac construction uses the P2 M Global Theory Dict Cover Fourier root mem  de900c755eac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/CoverFourierCoeffEqFiniteFourierSum.lean#L345-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/CoverFourierCoeffEqFiniteFourierSum.lean#L345-L358

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_29.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatchStatement
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_56.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CoverFourierCoeffEqFiniteFourierSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.CoverFourier
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ}
variable {X : Data E r}
variable {H : Host E} {Dw : Datum H}

theorem P2M_GlobalTheory_Dict_CoverFourier_root_mem__de900c755eac {l : Geo.Tor.Level H} {L : Lt E r} {N : ℕ} {Y : Fin r → E} (h1 : (l.M : 𝓞 E) • Y ∈ L)
    (h2 : ∃ j : ℕ, ∀ s ∈ l.Mb ^ j, ∃ u ∈ L, s • Y = (2 * N) • u) {s k : ℤ} (hs : s = 1 + k * l.M) {a : E}
    (has : IsIntegral ℤ ((s : E) * a)) (haN : IsIntegral ℤ ((N : E) * a)) : a • (l.M : E) • Y ∈ L := by sorry

alias «GlobalTheory».«Dict».«CoverFourier».«root_mem'» := P2M_GlobalTheory_Dict_CoverFourier_root_mem__de900c755eac

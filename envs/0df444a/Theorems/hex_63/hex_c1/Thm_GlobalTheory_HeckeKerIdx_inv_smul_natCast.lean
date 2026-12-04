-- Prove2me | Theorems.hex_63.hex_c1.Thm_GlobalTheory_HeckeKerIdx_inv_smul_natCast
-- name    : GlobalTheory.HeckeKerIdx.inv_smul_natCast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:53:30.805864+00:00
-- url     : https://prove2.me/theorems/63c1a6b2-c613-5cb3-8aa8-f53410b46359
-- title:
--   Hecke Ker Idx: inv smul nat Cast
-- statement:
--   The Hecke Ker Idx construction uses the inv smul nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeKerLatticeBounds.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeKerLatticeBounds.lean#L24-L27

import Mathlib
import Definitions.hex_6d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLiftKer
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_81.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKerLatticeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
set_option autoImplicit false
open GlobalTheory GlobalTheory.HeckeKerIdx
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {σ : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)}

theorem GlobalTheory.HeckeKerIdx.inv_smul_natCast {La : Type} [AddCommGroup La] [Module (𝓞 E) La] (P : La →+ (Fin g → ℂ)) {n : ℕ}
    (hn : n ≠ 0) (w : La) : ((n : ℂ))⁻¹ • P ((n : 𝓞 E) • w) = P w := by sorry

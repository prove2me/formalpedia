-- Prove2me | Theorems.hex_64.hex_f5.Thm_PositivityTheory_HtPt_Ma_twist_mem
-- name    : PositivityTheory.HtPt.Ma.twist_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:43:21.130102+00:00
-- url     : https://prove2.me/theorems/64f5215f-1aba-5bcc-8dc2-1ff508922b98
-- title:
--   Ma: twist mem
-- statement:
--   The Ma construction uses the twist mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MaSerre.lean#L35-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MaSerre.lean#L35-L66

import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_f5.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenOnChart
import Definitions.hex_4a.hex_96.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaSerre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ma
open ChCoh
variable {o : Type} [CommRing o] {Ω : Type} [Field Ω] [Algebra o Ω] {κ : Type} [Finite κ] {x : κ → Ω}
  (M : PModel o x) {E : Type} [AddCommGroup E] [Module Ω E] (L : Lat M.ξ E)

theorem PositivityTheory.HtPt.Ma.twist_mem {c j : κ} {t : Set E}
    (ht : ∀ p : Cpt M.ξ, InChart M.ξ x j p → L p = Submodule.span (regAt M.ξ p) t) {e : E}
    (he : ∀ p : Cpt M.ξ, InChart M.ξ x c p → e ∈ L p) :
    ∃ m : ℕ, ∀ p : Cpt M.ξ, InChart M.ξ x j p → (x c / x j) ^ m • e ∈ L p := by sorry

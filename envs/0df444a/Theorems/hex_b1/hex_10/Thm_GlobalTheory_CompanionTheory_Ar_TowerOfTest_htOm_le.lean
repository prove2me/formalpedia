-- Prove2me | Theorems.hex_b1.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_TowerOfTest_htOm_le
-- name    : GlobalTheory.CompanionTheory.Ar.TowerOfTest.htOm_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:52:45.568498+00:00
-- url     : https://prove2.me/theorems/b110234a-3957-52cd-b121-dedf1936f0a1
-- title:
--   Tower Of Test: ht Om le
-- statement:
--   The Tower Of Test construction uses the ht Om le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/SplitCompsOfIsTowerOf.lean#L126-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/SplitCompsOfIsTowerOf.lean#L126-L127

import Mathlib
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_ae.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitCompsOfIsTowerOf
import Theorems.hex_f5.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_htOm_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TowerOfTest
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
variable {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ} {Ω : Type} [Field Ω]
  {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}

theorem GlobalTheory.CompanionTheory.Ar.TowerOfTest.htOm_le (𝔐 : HodgeCpt Y S y) (n : ℕ) (q : Cpt 𝔐.ξ) : 𝔐.M.htOm 𝔐.t.PP.L n q ≤ 𝔐.M.omLat q := by sorry

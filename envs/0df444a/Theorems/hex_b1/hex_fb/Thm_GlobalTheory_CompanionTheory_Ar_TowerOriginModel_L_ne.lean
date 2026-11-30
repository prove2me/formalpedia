-- Prove2me | Theorems.hex_b1.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_TowerOriginModel_L_ne
-- name    : GlobalTheory.CompanionTheory.Ar.TowerOriginModel.L_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:42:51.18759+00:00
-- url     : https://prove2.me/theorems/b1fb605e-6da9-5801-bc1c-d9425b96017d
-- title:
--   Tower Origin Model: L ne
-- statement:
--   The Tower Origin Model construction uses the L ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/BadExists.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/BadExists.lean#L24-L34

import Mathlib
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_21.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BadExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TowerOriginModel
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l}

theorem GlobalTheory.CompanionTheory.Ar.TowerOriginModel.L_ne (H : Host E) :
    haveI : Fact H.d.Prime := ⟨H.d_prime⟩
    DirichletCharacter.LFunction
      ((quadraticChar (ZMod H.d)).ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ H.d) 1 ≠ 0 := by sorry

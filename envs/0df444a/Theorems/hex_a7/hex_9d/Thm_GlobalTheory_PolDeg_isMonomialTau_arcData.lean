-- Prove2me | Theorems.hex_a7.hex_9d.Thm_GlobalTheory_PolDeg_isMonomialTau_arcData
-- name    : GlobalTheory.PolDeg.isMonomialTau_arcData
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:39:29.951486+00:00
-- url     : https://prove2.me/theorems/a79d9693-0af0-5c8a-b1bc-d8ce0d661602
-- title:
--   Pol Deg: is Monomial Tau arc Data
-- statement:
--   The Pol Deg construction uses the is Monomial Tau arc Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InhabitedAndRefines.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InhabitedAndRefines.lean#L33-L47

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_a7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InhabitedAndRefines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg
variable {R : Type} [CommRing R] [IsDomain R]
open GlobalTheory.ToricData ReciprocityTheory.ChartRestriction.G.Out.InhTate

theorem GlobalTheory.PolDeg.isMonomialTau_arcData (k : Type) [Field k] {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (be : LinearMap.BilinForm ℤ X) (hs : ∀ y z, be y z = be z y) (hp : ∀ y, y ≠ 0 → 0 < be y y)
    (he : ∀ y, (2 : ℤ) ∣ be y y) :
    (ofDeg (arcData k be hs hp he).toPre (arcData k be hs hp he).tau_bimult).IsMonomialTau
      ![PowerSeries.X] ![be] := by sorry

-- Prove2me | Theorems.hex_cb.hex_e9.Thm_GlobalTheory_CompanionTheory_HopfC_tmap_tmap
-- name    : GlobalTheory.CompanionTheory.HopfC.tmap_tmap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:27:20.554343+00:00
-- url     : https://prove2.me/theorems/cbe9255d-88d8-4598-84a5-c02933ec8966
-- title:
--   Hopf C: tmap tmap
-- statement:
--   The Hopf C construction uses the tmap tmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1CoboundaryMemBoundaries.lean#L327-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1CoboundaryMemBoundaries.lean#L327-L335

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp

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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}
variable (F)
variable {F}
variable (F)
variable {F}

theorem GlobalTheory.CompanionTheory.HopfC.tmap_tmap {A A' A'' B B' B'' : Type} [CommRing A] [CommRing A'] [CommRing A''] [CommRing B] [CommRing B']
    [CommRing B''] [Algebra R A] [Algebra R A'] [Algebra R A''] [Algebra R B] [Algebra R B'] [Algebra R B'']
    (f : A →ₐ[R] A') (f' : A' →ₐ[R] A'') (g : B →ₐ[R] B') (g' : B' →ₐ[R] B'') (t : A ⊗[R] B) :
    Algebra.TensorProduct.map f' g' (Algebra.TensorProduct.map f g t) =
      Algebra.TensorProduct.map (f'.comp f) (g'.comp g) t := by sorry

-- Prove2me | Theorems.hex_5b.hex_1a.Thm_GlobalTheory_HeckeEx_exists_isHeckeFam_carries
-- name    : GlobalTheory.HeckeEx.exists_isHeckeFam_carries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:31:13.738227+00:00
-- url     : https://prove2.me/theorems/5b1a02e9-036f-5caf-8658-3fcdecb99f4e
-- title:
--   Hecke Ex: exists is Hecke Fam carries
-- statement:
--   The Hecke Ex construction uses the exists is Hecke Fam carries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHeckeIsogenyFamilyPullbackCorrespondence.lean#L97-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHeckeIsogenyFamilyPullbackCorrespondence.lean#L97-L120

import Mathlib
import Definitions.hex_74.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HkLiftIsPullback
import Definitions.hex_77.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeUniversalIsogenyOnFibresLinearAtRingPointStatement
import Definitions.hex_bd.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeUniversalIsogenyOnFibresPreservesOriginStatement
import Definitions.hex_1e.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGeneratorHeckeIsogenyLineBundleQuotientStatement
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivHeckeKernelSchemePointsHeckeKernels
import Definitions.hex_af.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfIsGen
import Definitions.hex_2d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTransferPts
import Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
import Definitions.hex_b1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeIsogenyFamilyPullbackCorrespondence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeEx
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HeckePoint GlobalTheory.HeckeFrCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {P : Ideal (𝓞 E)} {p i : ℕ}

theorem GlobalTheory.HeckeEx.exists_isHeckeFam_carries : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (P : Ideal (𝓞 E)) (p i : ℕ) (Z : Corr Xo P p i), admitted l P p → ∀ (T : Type) [CommRing T] (h : Sp T ⟶ Z.Hk) (x x' : Sp T ⟶ Xo.X), x = h ≫ Z.π₁ → x' = h ≫ Z.π₂ → ∃ Ψ : Gx x ⟶ Gx x', IsHeckeFam P p i Ψ ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (χ : T →+* Ω) (x₁ x₁' : Sp Ω ⟶ Xo.X) (Ψ₁ : Gx x₁ ⟶ Gx x₁'), IsFib χ Ψ Ψ₁ → Z.toKerScheme.Carries (spMap χ ≫ h) x₁ (transKer Xo.univ.t.G Ψ₁) := by sorry

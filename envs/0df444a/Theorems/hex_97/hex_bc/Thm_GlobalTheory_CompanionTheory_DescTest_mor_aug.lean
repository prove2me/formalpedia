-- Prove2me | Theorems.hex_97.hex_bc.Thm_GlobalTheory_CompanionTheory_DescTest_mor_aug
-- name    : GlobalTheory.CompanionTheory.DescTest.mor_aug
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:05:05.414698+00:00
-- url     : https://prove2.me/theorems/97bcc27d-99ac-5f26-aad4-dde03b031d6e
-- title:
--   Desc Test: mor aug
-- statement:
--   The Desc Test construction uses the mor aug property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DescOfDes.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DescOfDes.lean#L65-L68

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_42.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementProperties
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Definitions.hex_3e.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DescOfDes
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
universe w v u t
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DescTest
variable {𝓐 : Type u} [Category.{v} 𝓐] (W : ObjectProperty 𝓐) (P : 𝓐 ⥤ Type t)
variable {R : Type} [CommRing R] (Ff : 𝓐 ⥤ ModuleCat.{w} R) (Gf : P.Elements ⥤ ModuleCat.{w} R)
  (θ : ∀ T : P.Elements, Ff.obj T.1 ≃ₗ[R] Gf.obj T)
  (hθ : ∀ {T T' : P.Elements} (f : T ⟶ T') (x : Ff.obj T.1),
    θ T' ((Ff.map f.1).hom x) = (Gf.map f).hom (θ T x))
include hθ

theorem GlobalTheory.CompanionTheory.DescTest.mor_aug (T : P.Elements) (y : Ff.obj T.1) :
    (mor W P Ff Gf θ hθ T).hom.f 0 (ptsAug W.ι Ff T.1 y) = unAug Gf (jG W P) T (θ T y) := by sorry

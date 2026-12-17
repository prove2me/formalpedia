-- Prove2me | Theorems.hex_a3.hex_97.Thm_UpperTheory_level_flag_compact_point
-- name    : UpperTheory.level_flag_compact_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:24:24.595481+00:00
-- url     : https://prove2.me/theorems/a3975384-930c-5709-b2ba-6b0d1d053326
-- title:
--   Upper Theory: level flag compact point
-- statement:
--   The Upper Theory construction uses the level flag compact point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LevelFlagCompactPoint.lean#L64-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LevelFlagCompactPoint.lean#L64-L86

import Mathlib
import Definitions.hex_02.hex_58.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagCarriesEigenframe
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsMatch
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_78.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCombinationPreservedByBaseChange
import Definitions.hex_d1.hex_d7.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DominatesLiftUnique
import Definitions.hex_15.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelFlagCompactPoint
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ConsGeo

theorem UpperTheory.level_flag_compact_point :
    ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p} {O : Type} [CommRing O] {β : O →+* i₀.c.F} {Z : LocM.Mdl Y i₀} {T : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model (Xo i₀.l) i₀.c β} {F : Type} [Field F] {e : F ≃+* i₀.c.F} (L : Lev Z T) (C : FlagCpt T e) {k : Type} [Field k] (w : Sp k ⟶ Z.X) (q : Sp k ⟶ C.Y.X), Match L C w q → w (closedPoint k) ∈ Z.opn ∧ C.π (q (closedPoint k)) ∈ Set.range T.jQ ∧ (∃ f : Z.i.c.F →+* k, w ≫ Z.s = spMap f ≫ spMap (Z.i.c.V W).subtype ∧ q ≫ C.π ≫ genStr T = spMap f ≫ spMap (incl Z)) ∧ ∀ (k' : Type) [Field k'] (ψ : k →+* k'), Match L C (spMap ψ ≫ w) (spMap ψ ≫ q) := by sorry

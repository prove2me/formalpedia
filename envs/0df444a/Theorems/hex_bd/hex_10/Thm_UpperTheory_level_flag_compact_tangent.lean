-- Prove2me | Theorems.hex_bd.hex_10.Thm_UpperTheory_level_flag_compact_tangent
-- name    : UpperTheory.level_flag_compact_tangent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T06:50:12.877426+00:00
-- url     : https://prove2.me/theorems/bd10d862-17bb-5437-93c0-88e6053f3fc2
-- title:
--   Upper Theory: level flag compact tangent
-- statement:
--   The Upper Theory construction uses the level flag compact tangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LevelFlagCompactTangent.lean#L102-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LevelFlagCompactTangent.lean#L102-L142

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsMatch
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_02.hex_58.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagCarriesEigenframe
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_93.hex_01.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelFlagCompactTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open UpperTheory.FibreFlagLift GlobalTheory.ShFam.Pad.Pull GlobalTheory.LieMet GlobalTheory.ConsGeo

theorem UpperTheory.level_flag_compact_tangent :
    ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p} {O : Type} [CommRing O] {β : O →+* i₀.c.F} {Z : LocM.Mdl Y i₀} {T : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model (Xo i₀.l) i₀.c β} {F : Type} [Field F] {e : F ≃+* i₀.c.F} (L : GlobalTheory.ConsGeo.Lev Z T) (C : FlagCpt T e), (∀ τ k, k ≤ Dw.mult τ → k ∈ Z.ty τ) → ∀ {k : Type} [Field k] (q : Sp k ⟶ C.Y.X) (y₂ : Sp k ⟶ (Xo Z.i.l).XF Z.i.c), q ≫ C.π = y₂ ≫ L.r ≫ T.jQ → ∃! w : Sp k ⟶ Z.X, w ≫ Z.π = y₂ ≫ (Y Z.i).j ∧ GlobalTheory.ConsGeo.Match L C w q := by sorry

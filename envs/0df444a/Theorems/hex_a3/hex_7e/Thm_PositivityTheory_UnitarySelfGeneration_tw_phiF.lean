-- Prove2me | Theorems.hex_a3.hex_7e.Thm_PositivityTheory_UnitarySelfGeneration_tw_phiF
-- name    : PositivityTheory.UnitarySelfGeneration.tw_phiF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:56:14.300233+00:00
-- url     : https://prove2.me/theorems/a37e7bfe-ac4f-5b6c-8112-7dfbfe1bd1c3
-- title:
--   Unitary Self Generation: tw phi F
-- statement:
--   The Unitary Self Generation construction uses the tw phi F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwPhiF.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwPhiF.lean#L19-L24

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_c9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwoModelsCommonCoverCompare
import Definitions.hex_4d.hex_89.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwPhiF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration

theorem PositivityTheory.UnitarySelfGeneration.tw_phiF : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (oF : Obj D l (baseKA l) (pullback.fst Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom) ≫ Xo.s)) (m0 : ObjMap oF Xo.univ (pullback.fst _ _)) (g : HostAut H) (Φ : Xo.X ≅ Xo.X) (n : SABMap (twistSAB Xo.univ.t g) Xo.univ.t Φ.hom), Φ.hom ≫ Xo.s = Xo.s → ∃ (ΦF : Xo.XF c ≅ Xo.XF c) (ν : SABMap (twistSAB oF.t g) oF.t ΦF.hom), ΦF.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Φ.hom ∧ ΦF.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧ ν.φ ≫ m0.toSABMap.φ = (twistMap m0.toSABMap g).φ ≫ n.φ := by sorry

-- Prove2me | Theorems.hex_cd.hex_93.Thm_P2M_LevelTowerAlt_finrank_eig__39ebb63da47b
-- name    : P2M_LevelTowerAlt_finrank_eig__39ebb63da47b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:21.226277+00:00
-- url     : https://prove2.me/theorems/cd932acc-7573-5b11-a4e5-d755319ba0ab
-- title:
--   P2 M Level Tower Alt finrank eig  39ebb63da47b: P2 M Level Tower Alt finrank eig  39ebb63da47b
-- statement:
--   The P2 M Level Tower Alt finrank eig  39ebb63da47b construction uses the P2 M Level Tower Alt finrank eig  39ebb63da47b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsAction.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsAction.lean#L22-L29

import Definitions.hex_fb.hex_80.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemOfEig
import Definitions.hex_31.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuesOfFrame
import Definitions.hex_0b.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartIntegralPointAltBis
import Definitions.hex_63.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianHomLieExtends
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_bb.hex_f6.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω]
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
  {L : Type} [Field L] [NumberField L] {z : Sp (𝓞 L) ⟶ 𝔐.X}
  {P : AbPart 𝔐.t (spMap (algebraMap (𝓞 L) L) ≫ z)} {V : Type} [AddCommGroup V] [Module L V] [Module (𝓞 L) V]
  [IsScalarTower (𝓞 L) L V] {MV : LieModel P.tK.G (𝟙 (Sp L)) V} {A : LinPt E L (CMType H) V}

theorem P2M_LevelTowerAlt_finrank_eig__39ebb63da47b (h : 𝔐.IsLinPtOf z P MV A) (s : CMType H ⊕ CMType H) :
    Module.finrank L (eigSp A.ρ (A.σ s)) = labelRk D s := by sorry

alias «LevelTowerAlt».«finrank_eig'» := P2M_LevelTowerAlt_finrank_eig__39ebb63da47b

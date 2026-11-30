-- Prove2me | Theorems.hex_7a.hex_d8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_X_value__3c0cde020119
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_DVR_X_value__3c0cde020119
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:16:32.815209+00:00
-- url     : https://prove2.me/theorems/7ad8cee9-c718-468d-8c8f-1ebe9b505623
-- title:
--   P2 M Reciprocity Theory Chart Restriction G DVR X value  3c0cde020119: P2 M Reciprocity Theory Chart Restriction G DVR X value  3c0cde020119
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G DVR X value  3c0cde020119 construction uses the P2 M Reciprocity Theory Chart Restriction G DVR X value  3c0cde020119 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/XValuePf.lean#L115-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/XValuePf.lean#L115-L199

import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O D.X]
set_option maxHeartbeats 800000

theorem P2M_ReciprocityTheory_ChartRestriction_G_DVR_X_value__3c0cde020119 (hGF : GlobalFnsSt) (hB : D.TauBimult) (oa : D.OAct O) (w0 : O) (hΨ : TraceFormTwistIso D oa w0)
    (a : O) (N : ℕ) (hN : a * star a = (N : O)) (hN1 : 1 ≤ N) (k : ℕ)
    (X : LB.Gen (LB.LinComb D.P.L (K := Fin 2) ![𝟙 D.P.A.left, (oa.onB.act a).left]
        ![((k * N : ℕ) : ℤ), -(k : ℤ)])) (hX : X.IsGen)
    (hXn : LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ X (eSec D.P.A))
        (GeneratorPullback.powGen D.P.L _ _ D.rig (k * (N - 1))))
    (mu : D.X) :
    LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ X (ptK (D.c mu)))
      (LB.mulGen D.P.L _ _ _ _
        (GeneratorPullback.powGen D.P.L _ _ (LB.invGen D.P.L _ _ (D.psi mu)) (k * N))
        (GeneratorPullback.powGen D.P.L _ _ (D.psi (a • mu)) k)) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«DVR».«X_value'» := P2M_ReciprocityTheory_ChartRestriction_G_DVR_X_value__3c0cde020119
